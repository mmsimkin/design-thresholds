module

public import DesignThresholds.PartiteNamedCopies

@[expose] public section

/-! Realize a complete bounded signed array by disjoint simple physical
partite copies, under sparse ridge and saturation constraints. -/
noncomputable section
namespace DesignThresholds.PartiteLift
open Finset ReservePattern Replacement Template.Copies
open scoped Classical
variable {q n h : ℕ}

theorem physical_copies {E : Type*} [DecidableEq E] (A : Finset (Fin q)) (kA : A.card=h+1)
    (z : SignedRows (Fin q) (Fin n)) (O : Physical q n) (G : Set (Physical q n))
    (face : E→Physical q n) (W : Finset E) (forbidden : Finset (Physical q n))
    {w Q labels width n₀ : ℕ} {L : ℕ→ℝ} {C a ε δ δ₀ ε₀ : ℝ}
    (cal : PlacementCalibration (h+1) Q labels width C a L δ₀ ε₀ n₀)
    (rq : h+1<q) (hn : n₀≤n) (ep : 0<ε) (small : ε≤ε₀) (dp : δ≤δ₀) (ap : 0≤a)
    (room : O.card+w*(h+1)+w*(q*(2^q+1))≤labels)
    (count : (w*(q.choose (h+1))^2)*2^(h+1)≤Q)
    (host : LowerHost q (h+1) n δ G) (ban : ∀T∈G,T.card=h → (degree forbidden T:ℝ)≤(δ+a*ε)*n)
    (sizes : ∀e∈W,(face e).card=h+1) (load : ∀T : Physical q n,T.card≤h →
      ((through face W T).card:ℝ)≤L T.card*ε*(n:ℝ)^(h+1-T.card))
    (cap : mass z≤w) (typed : ∀b∈z.support,Typed A b) (good : ∀b∈z.support,Robust.GoodFace G b)
    (passed : ∀b∈z.support,∀T⊆b,T.card≤h → ¬T⊆O →
      ((through face W T).card:ℝ)<L T.card*ε*(n:ℝ)^(h+1-T.card)/2) :
    ∃J : Finset (Physical q n), J⊆partite q n (h+1) ∧ J.card≤w*(q.choose (h+1))^2 ∧
      (fun e=>indicator J e-z e)∈balancedGroup q (h+1) n ∧
      ∀e∈J,Robust.GoodFace G e ∧ e∉forbidden ∧ e∉W.image face ∧
        (∃b∈z.support,e∩O⊆b) ∧ ∀T⊆e,T.card≤h → ¬T⊆O →
          ((through face W T).card:ℝ)<L T.card*ε*(n:ℝ)^(h+1-T.card)/2 := by
  let D := O∪z.support.biUnion id
  let idx := occurrences univ (h+1) z
  let I := ↥idx
  let old : ↥D↪Fin q×Fin n := Function.Embedding.subtype _
  let row (i : I) := univ.filter fun o : ↥D=>o.val∈i.val.1
  let pos (i : I) := copySign (z i.val.1)
  have inSupp (i : I) : i.val.1∈z.support := by
    have nonzero := (mem_occurrences.mp i.property).2
    exact Finsupp.mem_support_iff.mpr (fun zero=>by simp [zero] at nonzero)
  have size (b) (hb:b∈z.support) : b.card=h+1 := (typed_card (typed b hb)).trans kA
  have contains (i : I) : i.val.1⊆D := fun v hv=>mem_union_right _ (mem_biUnion.mpr ⟨i.val.1,inSupp i,hv⟩)
  have mapped (i : I) : (row i).map old=i.val.1 := by
    ext v;simp only [mem_map,row,mem_filter,mem_univ,true_and]
    exact ⟨fun ⟨o,ho,eq⟩=>eq ▸ ho,fun hv=>⟨⟨v,contains i hv⟩,hv,rfl⟩⟩
  have tp (i : I) : (row i).image (fun o=>(old o).1)=A := by
    have ht := (typed _ (inSupp i)).1
    rw [←mapped i,map_eq_image,image_image] at ht;exact ht
  have rainbow (i : I) : Set.InjOn (fun o=>(old o).1) (row i:Set ↥D) := by
    intro x hx y hy eq
    exact Subtype.ext ((typed _ (inSupp i)).2 (mem_filter.mp hx).2 (mem_filter.mp hy).2 eq)
  have rank := mem_ordinary.mpr kA
  let F := TopCopies.shape (r:=h+1) old A row tp rainbow univ pos
  have iSize : Fintype.card I≤w := by
    rw [Fintype.card_coe,card_occurrences]
    exact_mod_cast (signed_mass z size).le.trans cap
  have dSize : D.card≤O.card+w*(h+1) := by
    have nz : z.support.card≤w := by exact_mod_cast (support_card_le_mass z).trans cap
    exact (card_union_le ..).trans (Nat.add_le_add_left ((card_biUnion_le_card_mul _ _ _ (fun t ht=>(size t ht).le)).trans (Nat.mul_le_mul_right _ nz)) _)
  have total : F.card≤w*(q.choose (h+1))^2 := (TopCopies.size old A row tp rainbow rank univ pos).trans (by simpa using Nat.mul_le_mul_right ((q.choose (h+1))^2) iSize)
  have rows (b) (hb:b∈F) := TopCopies.shape_rows old A row tp rainbow rank univ pos hb
  obtain ⟨σ,part,inj,off,_,checked⟩ := place_top_named F D TopCopies.part G face W forbidden cal rq hn ep small dp ap
    (by
      have labelsUse := Nat.mul_le_mul_right (q*(2^q+1)) iSize
      simpa [Position,Fintype.card_finset] using (Nat.add_le_add dSize labelsUse).trans room)
    ((Nat.mul_le_mul_right _ total).trans count) host ban sizes load (fun b hb=>by
      obtain ⟨_,_,i,_,sub⟩ := rows b hb;rw [mapped] at sub;exact sub.trans (contains i))
    (fun b hb=>by
      obtain ⟨ar,non,i,_,sub⟩ := rows b hb;rw [mapped] at sub
      refine ⟨ar,non,fun T ts=>good _ (inSupp i) T (ssubset_of_subset_of_ne (ts.trans sub) ?_)⟩
      intro eq;have sz := congrArg card eq
      have lt := card_pos.mpr non;have st := card_le_card ts;have sr := size _ (inSupp i);unfold arity at ar;omega)
    (TopCopies.shape_compatible old A row tp rainbow univ pos)
  have outside (j) (o : ↥D) : σ j≠old o := fun eq=>off j (eq ▸ o.property)
  let J := F.image (realize σ)
  obtain ⟨valid,balance⟩ := TopCopies.realize_shape old A row tp rainbow rank univ pos σ inj outside part
  have tokenSum (t : Physical q n) :
      (∑i : I,(if pos i then (1:ℤ) else -1)*indicator {(row i).map old} t)=z t := by
    simp_rw [mapped]
    change (∑i : ↥(occurrences univ (h+1) z),_)=_
    rw [signed_tokens univ (h+1) z (fun b=>indicator {b} t)]
    by_cases sz : t.card=h+1
    · simp [indicator,sz]
    · have zero : z t=0 := Finsupp.notMem_support_iff.mp (fun ht=>sz (size t ht))
      simp [indicator,sz,zero]
  refine ⟨J,valid,card_image_le.trans total,(by simpa only [tokenSum] using balance),?_⟩
  intro e mem
  obtain ⟨b,hb,rfl⟩ := mem_image.mp mem
  obtain ⟨_,_,i,_,sub⟩ := rows b hb
  rw [mapped] at sub
  have actual := checked b hb
  have sr := (mem_partite.mp (valid (mem_image_of_mem (realize σ) hb))).1
  have bans := (actual _ Subset.rfl).2 (by omega)
  refine ⟨fun T inc=>((actual T inc.subset).1 (by have := card_lt_card inc;omega)).1,bans.1,bans.2,⟨_,inSupp i,?_⟩,?_⟩
  · intro x hx
    obtain ⟨belongs,inO⟩ := mem_inter.mp hx
    rcases mem_union.mp belongs with fixed|fresh
    · exact sub fixed
    · obtain ⟨j,_,rfl⟩ := mem_image.mp fresh
      exact (off j (mem_union_left _ inO)).elim
  · intro T ts small notOld
    by_cases fixed : T⊆b.1
    · exact passed _ (inSupp i) T (fixed.trans sub) small notOld
    · exact ((actual T ts).1 small).2 fixed

end DesignThresholds.PartiteLift
