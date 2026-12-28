module

public import DesignThresholds.PhysicalPieces
public import DesignThresholds.TemplateFinalization
public import DesignThresholds.PredicateTransport

@[expose] public section

/-! Assemble the installed physical sites, charging their candidate blocks
to the copy pool and added faces. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset PartiteLift Choices RefinedAbsorption
open scoped Classical
variable {q n h : ℕ} {T : Type} [Fintype T]
variable {rows : T→Finset (Physical q n)} {X : Finset (Physical q n)} {G : Network rows X}

private theorem join_degree (A B : Finset (Physical q n)) (S : Physical q n) :
    (degree (A∪B) S:ℝ)≤degree A S+degree B S := by
  unfold degree;rw [filter_union];exact_mod_cast card_union_le ..

private theorem final_bounds (X A P : Finset (Physical q n)) (xr : X⊆partite q n (h+1))
    (pack : Template.TopPlacement.AbstractPacking (h+1) 240 X A P (fun L => Robust.Balanced q (h+1) n (fun e => if e∈L then 1 else 0)))
    (legalP : P⊆partite q n q) (legalA : A⊆partite q n (h+1))
    (load : ∀ S : Physical q n,S.card≤h+1 → degree P S≤240*degree (X∪A) S)
    (select : ∀ L⊆X,Robust.Balanced q (h+1) n (fun f=>if f∈L then 1 else 0) →
      ∃ Y⊆P,IsDecomposition q (h+1) (L∪A) Y)
    {D K ξ η : ℝ} (budget : 240*((D+K)*ξ)≤η)
    (total : ∀ S∈partite q n h,(degree (X∪A) S:ℝ)≤(D+K)*ξ*n) :
    ∃ A P : Finset (Physical q n),A∪X⊆partite q n (h+1) ∧ Disjoint A X ∧
      (∀S∈partite q n h,(degree A S:ℝ)≤η*n) ∧ (∀S∈partite q n h,(degree P S:ℝ)≤η*n) ∧
      P⊆partite q n q ∧ (∀Q∈P,Q.powersetCard (h+1)⊆A∪X) ∧
      (∀ f∈partite q n (h+1),degree P f≤240) ∧
      ∀ L⊆X,Robust.Balanced q (h+1) n (fun f=>if f∈L then 1 else 0) →
        ∃ Y⊆P,IsDecomposition q (h+1) (A∪L) Y := by
  have scale (S) (hs : S∈partite q n h) : (240:ℝ)*degree (X∪A) S≤η*n := by
    have fee := mul_le_mul_of_nonneg_left (total S hs) (show (0:ℝ)≤240 by norm_num)
    apply fee.trans;rw [←mul_assoc];exact mul_le_mul_of_nonneg_right budget (Nat.cast_nonneg n)
  refine ⟨A,P,union_subset legalA xr,pack.disjoint.symm,?_,?_,legalP,?_,?_,?_⟩
  · intro S hs
    have inc : (degree A S:ℝ)≤degree (X∪A) S := Nat.cast_le.mpr (degree_mono subset_union_right S)
    exact inc.trans ((le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num : (1:ℝ)≤240)).trans (scale S hs))
  · intro S hs
    have size : S.card≤h+1 := (mem_partite.mp hs).1.trans_le (Nat.le_succ h)
    have fee := Nat.cast_le (α:=ℝ).mpr (load S size)
    push_cast at fee
    exact fee.trans (scale S hs)
  · intro Q hQ;simpa only [union_comm] using pack.supported Q hQ
  · intro f hf
    have sz := (mem_partite.mp hf).1
    by_cases old : f∈X∪A
    · simpa [degree,mem_powersetCard,sz] using pack.face_load f old
    · have empty : P.filter (f⊆·)=∅ := eq_empty_iff_forall_notMem.mpr (fun Q hQ =>
        old (pack.supported Q (mem_filter.mp hQ).1 (mem_powersetCard.mpr ⟨(mem_filter.mp hQ).2,sz⟩)))
      simp [degree,empty]
  · intro L sub bal;obtain ⟨Y,inc,dec⟩ := select L sub bal
    exact ⟨Y,inc,by simpa only [union_comm] using dec⟩


theorem assembled_template (z : PlacedCopies G (h+1)) (rq : h+1≤q) (xr : X⊆partite q n (h+1))
    (near : ∀ a : Atom G,(univ.filter (fun j => a∈members G j)).card≤120)
    (activate : ∀ L⊆X,Robust.Balanced q (h+1) n (fun e => if e∈L then 1 else 0) →
      ∃ U : Finset (Piece G),∀ a : Atom G,(U.filter (fun j => a∈members G j)).card=if actual G a=true ∧ a.1∉L then 0 else 1)
    {b : ℕ} (data : Piece G→AbsData q n) (valid : ∀j,AbsValid h b (fullHost q n) z.pool (z.piece j) (data j))
    (sep : ∀i j,i≠j → Disjoint (data i).extra (data j).extra)
    {K D ξ η : ℝ} (budget : 240*((D+K)*ξ)≤η)
    (pool : ∀ S∈partite q n h,(degree z.pool S:ℝ)≤K*ξ*n)
    (extra : ∀ S∈partite q n h,(degree (univ.biUnion (fun j => (data j).extra)) S:ℝ)≤D*ξ*n) :
    ∃ A P : Finset (Physical q n),A∪X⊆partite q n (h+1) ∧ Disjoint A X ∧
      (∀S∈partite q n h,(degree A S:ℝ)≤η*n) ∧ (∀S∈partite q n h,(degree P S:ℝ)≤η*n) ∧
      P⊆partite q n q ∧ (∀Q∈P,Q.powersetCard (h+1)⊆A∪X) ∧
      (∀ f∈partite q n (h+1),degree P f≤240) ∧
      ∀ L⊆X,Robust.Balanced q (h+1) n (fun f=>if f∈L then 1 else 0) →
        ∃ Y⊆P,IsDecomposition q (h+1) (A∪L) Y := by
  let accept (L : Finset (Physical q n)) := Robust.Balanced q (h+1) n (fun e => if e∈L then 1 else 0)
  have roots : (univ.filter (fun a : Atom G => actual G a=true)).image Sigma.fst=X := by
    ext f
    constructor
    · intro hf;obtain ⟨a,ha,rfl⟩ := mem_image.mp hf;exact actual_mem G a (mem_filter.mp ha).2
    · intro hf;obtain ⟨a,eq,yes⟩ := actual_exists G hf;exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,yes⟩,eq⟩
  have avoid (i) (a : Atom G) : Disjoint (data i).extra (z.copy a) := disjoint_left.mpr (fun f hf ha =>
    ((valid i).safe f hf).2 (mem_biUnion.mpr ⟨a,mem_univ _,ha⟩))
  obtain ⟨pack,legalP,legalA,load,select⟩ := final_template rq X accept (members G) (actual G) Sigma.fst z.copy
    (fun i => (data i).extra) (fun i => (data i).on) (fun i => (data i).off) roots z.single z.legal z.distinct sep avoid
    (fun i => ⟨(valid i).inactive,by simpa only [union_comm,PlacedCopies.piece] using (valid i).active⟩)
    (fun i => by simpa only [union_comm] using (valid i).blocks)
    (fun a => by
      apply le_trans _ (near a)
      apply le_of_eq
      with_reducible exact PredicateTransport.univ_filter_card (fun _=>Iff.rfl))
    (fun L sub ok => by
      obtain ⟨U,choice⟩ := activate L sub ok
      refine ⟨U,fun a=>?_⟩
      refine Eq.trans ?_ ((choice a).trans ?_)
      · with_reducible exact PredicateTransport.filter_card (fun _=>Iff.rfl)
      · exact PredicateTransport.ite_nat 0 1)
  let E := univ.biUnion (fun i => (data i).extra)
  let A := E∪z.base
  let P := univ.biUnion (fun i => (data i).on∪(data i).off)
  have combine : X∪A=E∪z.pool := by
    rw [PlacedCopies.pool,z.support]
    dsimp only [A]
    ac_rfl
  have total (S) (hs : S∈partite q n h) : (degree (X∪A) S:ℝ)≤(D+K)*ξ*n := by
    rw [combine]
    exact (join_degree E z.pool S).trans ((add_le_add (extra S hs) (pool S hs)).trans_eq (by ring))
  exact final_bounds X A P xr pack legalP legalA load select budget total

end DesignThresholds.PartiteList
