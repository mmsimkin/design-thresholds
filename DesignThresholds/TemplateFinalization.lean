module

public import DesignThresholds.PlacedStates
public import DesignThresholds.SwitchActivation
public import DesignThresholds.PartiteGround

@[expose] public section

/-! From placed signed copies and rooted absorber states to a single physical
partite template. Duplicate candidate blocks are identified after the
occurrence load has been bounded. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset Shared RefinedAbsorption Template
open scoped Classical
variable {A I : Type} [Fintype A] [Fintype I]
variable {q r n : ℕ}
local notation "Face" => Finset (Fin q×Fin n)

omit [Fintype I] in
private theorem match_counts (members : I→Finset A) (U : Finset I) (keep : A→Prop) [DecidablePred keep]
    (counts : ∀a,(U.filter (fun i=>a∈members i)).card = if keep a then 1 else 0) :
    Matching members U ∧ covered members U=univ.filter keep := by
  constructor
  · intro i hi j hj a ai aj
    have small : (U.filter (fun k=>a∈members k)).card ≤ 1 := (counts a).le.trans (by split_ifs <;> decide)
    exact card_le_one.mp small _ (mem_filter.mpr ⟨hi,ai⟩) _ (mem_filter.mpr ⟨hj,aj⟩)
  · ext a
    have test : a∈covered members U ↔ (U.filter (fun i=>a∈members i)).Nonempty := by simp [mem_covered,Finset.Nonempty]
    rw [test,←card_pos,counts]
    by_cases yes : keep a <;> simp [yes]

private theorem active_union (actual : A→Bool) (root : A→Face) (J : A→Finset Face) (X L : Finset Face)
    (inside : L⊆X) (roots : (univ.filter (fun a=>actual a=true)).image root=X)
    (fixed : ∀a,actual a=true → J a={root a}) :
    (univ.filter (fun a => ¬(actual a=true ∧ root a∉L))).biUnion J =
      L ∪ (univ.filter (fun a=>actual a=false)).biUnion J := by
  ext f
  constructor
  · intro h
    obtain ⟨a,ha,hf⟩ := mem_biUnion.mp h
    by_cases yes : actual a=true
    · have on := (mem_filter.mp ha).2
      have rl : root a∈L := by by_contra off;exact on ⟨yes,off⟩
      rw [fixed a yes,mem_singleton] at hf
      exact mem_union_left _ (hf ▸ rl)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,by simpa using yes⟩,hf⟩)
  · intro h
    rcases mem_union.mp h with yes|h
    · obtain ⟨a,ha,eq⟩ := mem_image.mp (roots ▸ inside yes)
      have on := (mem_filter.mp ha).2
      exact mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,fun bad => bad.2 (eq ▸ yes)⟩,by rw [fixed a on,eq,mem_singleton]⟩
    · obtain ⟨a,ha,hf⟩ := mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,by simp [(mem_filter.mp ha).2]⟩,hf⟩

/-- The very same physical candidate system works for every accepted leftover.
The numerical constant 240 counts two states at each of at most 120 incident
abstract sites. Every lower-dimensional load is charged to its support. -/
theorem final_template (rq : r≤q) (X : Finset Face) (accept : Finset Face→Prop)
    (members : I→Finset A) (actual : A→Bool) (root : A→Face)
    (copy : A→Finset Face) (extra on off : I→Finset Face)
    (roots : (univ.filter (fun a=>actual a=true)).image root=X)
    (fixed : ∀a,actual a=true → copy a={root a})
    (legal : ∀a,copy a⊆partite q n r)
    (separate : ∀a b,a≠b → Disjoint (copy a) (copy b))
    (apart : ∀i j,i≠j → Disjoint (extra i) (extra j))
    (away : ∀i a,Disjoint (extra i) (copy a))
    (states : ∀i, IsDecomposition q r (extra i) (off i) ∧
      IsDecomposition q r (extra i ∪ (members i).biUnion copy) (on i))
    (blocks : ∀i,on i ∪ off i ⊆ partite q n q)
    (load : ∀a,(univ.filter (fun i=>a∈members i)).card≤120)
    (activate : ∀ L⊆X, accept L → ∃ U : Finset I, ∀ a,
        (U.filter (fun i=>a∈members i)).card=if actual a=true ∧ root a∉L then 0 else 1) :
    let Y := (univ : Finset I).biUnion extra ∪ (univ.filter (fun a=>actual a=false)).biUnion copy
    let P := (univ : Finset I).biUnion (fun i=>on i ∪ off i)
    TopPlacement.AbstractPacking r 240 X Y P accept ∧ P⊆partite q n q ∧ Y⊆partite q n r ∧
      (∀ C : Face,C.card≤r → degree P C≤240*degree (X∪Y) C) ∧
      ∀ L⊆X,accept L → ∃ selected⊆P,IsDecomposition q r (L∪Y) selected := by
  intro Y P
  let z : PieceStates univ members (powersetCard r : Face→Finset Face) :=
    ⟨copy,extra,on,off,separate,fun i _ j _=>apart i j,fun i _=>away i,
      fun i _=>(decomp_matching (states i).2).1,fun i _=>(decomp_matching (states i).1).1,
      fun i _=>(decomp_matching (states i).2).2,fun i _=>(decomp_matching (states i).1).2⟩
  have pl : P⊆partite q n q := biUnion_subset.mpr fun i _ => blocks i
  have owner {f} (hx : f∈X) : ∃a,actual a=true ∧ f∈copy a := by
    obtain ⟨a,ha,eq⟩ := mem_image.mp (roots ▸ hx)
    have yes := (mem_filter.mp ha).2
    exact ⟨a,yes,by rw [fixed a yes,eq,mem_singleton]⟩
  have faceX : X⊆partite q n r := by
    intro f hx;obtain ⟨a,_,ha⟩ := owner hx;exact legal a ha
  have dis : Disjoint X Y := by
    refine disjoint_left.mpr fun f hx hy => ?_
    obtain ⟨a,yes,ha⟩ := owner hx
    rcases mem_union.mp hy with extras|nonactual
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp extras;exact disjoint_left.mp (away i a) hi ha
    · obtain ⟨b,hb,fb⟩ := mem_biUnion.mp nonactual
      have dif : a≠b := fun eq => Bool.noConfusion (yes.symm.trans (eq ▸ (mem_filter.mp hb).2))
      exact disjoint_left.mp (separate a b dif) ha fb
  have faceY : Y⊆partite q n r := by
    apply union_subset _ (biUnion_subset.mpr fun a _ => legal a)
    apply biUnion_subset.mpr
    intro i _ f hf
    have cov := (decomp_matching (states i).1).2
    obtain ⟨b,hb,fb⟩ := (mem_covered _).mp (cov ▸ hf)
    have legalB := blocks i (mem_union_right _ hb)
    obtain ⟨inc,rank⟩ := mem_powersetCard.mp fb
    exact rank ▸ Bulk.Partite.downward legalB inc
  have allFaces (a : A) : copy a⊆X∪Y := by
    intro f hf
    by_cases yes : actual a=true
    · rw [fixed a yes,mem_singleton] at hf
      exact mem_union_left _ (roots ▸ mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,yes⟩,hf.symm⟩)
    · exact mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,by simpa using yes⟩,hf⟩))
  have support (b : Face) (hb : b∈P) : b.powersetCard r⊆X∪Y := by
    obtain ⟨i,_,state⟩ := mem_biUnion.mp hb
    have extras : extra i⊆X∪Y := (subset_biUnion_of_mem extra (mem_univ i)).trans
        (subset_union_left.trans subset_union_right)
    rcases mem_union.mp state with played|rest
    · exact ((states i).2.cliqueEdges_subset played).trans (union_subset extras (biUnion_subset.mpr fun a _ => allFaces a))
    · exact ((states i).1.cliqueEdges_subset rest).trans extras
  have faceCap (f : Face) : (P.filter (fun b=>f∈powersetCard r b)).card≤240 := by
    let through := z.occurrences.filter (fun t=>f∈powersetCard r t.2.2)
    have sub : P.filter (fun b=>f∈powersetCard r b)⊆through.image (fun t=>t.2.2) := by
      intro b hb
      obtain ⟨present,hit⟩ := mem_filter.mp hb
      obtain ⟨i,live,play⟩ := mem_biUnion.mp present
      rcases mem_union.mp play with play|rest
      · exact mem_image.mpr ⟨(i,true,b),mem_filter.mpr ⟨(z.mem_occurrences ..).mpr ⟨live,play⟩,hit⟩,rfl⟩
      · exact mem_image.mpr ⟨(i,false,b),mem_filter.mpr ⟨(z.mem_occurrences ..).mpr ⟨live,rest⟩,hit⟩,rfl⟩
    exact (card_le_card sub).trans (card_image_le.trans (z.occurrence_load f load))
  have result (L : Finset Face) (inside : L⊆X) (ok : accept L) : ∃ selected⊆P,
      Matching (powersetCard r) selected ∧ covered (powersetCard r) selected=L∪Y := by
    obtain ⟨U,chosen⟩ := activate L inside ok
    let keep (a : A) := ¬(actual a=true ∧ root a∉L)
    have count (a : A) : (U.filter (fun i=>a∈members i)).card = if keep a then 1 else 0 := by
      rw [chosen];by_cases test : actual a=true ∧ root a∉L <;> simp [keep,test]
    obtain ⟨m,cov⟩ := match_counts members U keep count
    obtain ⟨played,total⟩ := z.realize U (subset_univ _) m
    refine ⟨z.blocks U,z.blocks_subset U,played,?_⟩
    change covered _ _=univ.biUnion extra ∪ (covered members U).biUnion copy at total
    rw [cov,active_union actual root copy X L inside roots fixed] at total
    exact total.trans (by dsimp [Y];ac_rfl)
  have cap (C : Face) (small : C.card≤r) : degree P C ≤ 240*degree (X∪Y) C := by
    rw [Nat.mul_comm]
    apply lower_from_face_support P id (X∪Y) C small (fun b hb => rq.trans_eq (mem_partite.mp (pl hb)).1.symm) support
    intro f hf
    have rank := (mem_partite.mp ((union_subset faceX faceY) hf)).1
    convert faceCap f using 1
    congr 1;ext b;simp [rank]
  refine ⟨⟨fun f hf => (mem_partite.mp (faceX hf)).1,dis,support,fun f _ => faceCap f,result⟩,
    pl,faceY,cap,?_⟩
  intro L inside ok
  obtain ⟨B,sub,matchB,total⟩ := result L inside ok
  exact ⟨B,sub,Switch.RoleHistory.decomp_of_matching B _ (fun b hb => (mem_partite.mp (pl (sub hb))).1) matchB total⟩

end DesignThresholds.PartiteList
