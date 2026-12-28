module

public import DesignThresholds.Cascade

@[expose] public section

/-! Extension losses from persistent lower-set deletions in §§7–8. -/
namespace DesignThresholds.Cascade
variable {V : Type*} [DecidableEq V]

/-- The sets left by deleting every recorded set and all its supersets. -/
def Survives (records : Finset (Finset V)) (S : Finset V) : Prop :=
  ∀ R ∈ records, ¬ R ⊆ S

/-- Adding one record deletes precisely its supersets from the current good family. -/
theorem survives_insert (records : Finset (Finset V)) (R S : Finset V) :
    Survives (insert R records) S ↔ Survives records S ∧ ¬ R ⊆ S := by
  simp [Survives,and_comm]

omit [DecidableEq V] in
/-- Any missing finite set contains an inclusion-minimal missing subset.
This permits initializing persistent lists with the genuine input holes. -/
theorem minimal_hole (good : Set (Finset V)) {S : Finset V} (bad : S ∉ good) :
    ∃ R ⊆ S, R ∉ good ∧ ∀ T ⊂ R, T ∈ good := by
  classical
  let holes := S.powerset.filter (· ∉ good)
  have hs : S ∈ holes := Finset.mem_filter.mpr ⟨Finset.mem_powerset_self S,bad⟩
  obtain ⟨R,hR,hmin⟩ := holes.exists_min_image Finset.card ⟨S,hs⟩
  obtain ⟨hsub,hbad⟩ := Finset.mem_filter.mp hR
  refine ⟨R,Finset.mem_powerset.mp hsub,hbad,?_⟩
  intro T hT
  by_contra hb
  have mem : T ∈ holes := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    (hT.subset.trans (Finset.mem_powerset.mp hsub)),hb⟩
  exact (Finset.card_lt_card hT).not_ge (hmin T mem)

/-- For a live S, each lost extension v has a record T∪{v}, T⊆S.
The bound holds in a single available part L and at the empty set. -/
theorem deleted_extension_bound (records : Finset (Finset V)) (S L : Finset V) {b : ℝ}
    (live : Survives records S) (load : ∀ T ⊆ S,
      (((records.filter (fun R => R.card = T.card+1 ∧ T ⊆ R)).card):ℝ) ≤ b) :
    have lost := (L \ S).filter (fun v => ∃ R ∈ records, R ⊆ insert v S)
    (lost.card:ℝ) ≤ 2^S.card * b := by
  classical
  let lost := (L \ S).filter (fun v => ∃ R ∈ records, R ⊆ insert v S)
  let bad (T : Finset V) := (L \ S).filter (fun v => insert v T ∈ records)
  have sub : lost ⊆ S.powerset.biUnion bad := by
    intro v hv
    obtain ⟨hv,R,hR,hs⟩ := Finset.mem_filter.mp hv
    have hvr : v ∈ R := by
      by_contra hn
      apply live R hR
      intro x hx
      exact (Finset.mem_insert.mp (hs hx)).resolve_left (fun h => hn (h ▸ hx))
    have hT : R.erase v ⊆ S := by
      intro x hx
      exact (Finset.mem_insert.mp (hs (Finset.mem_erase.mp hx).2)).resolve_left (Finset.mem_erase.mp hx).1
    refine Finset.mem_biUnion.mpr ⟨R.erase v,Finset.mem_powerset.mpr hT,Finset.mem_filter.mpr ⟨hv,?_⟩⟩
    simpa only [Finset.insert_erase hvr] using hR
  have counts (T : Finset V) (hT : T ⊆ S) : ((bad T).card:ℝ) ≤ b := by
    apply le_trans _ (load T hT)
    apply Nat.cast_le.mpr (Finset.card_le_card_of_injOn (fun v => insert v T) ?_ ?_)
    · intro v hv
      obtain ⟨hv,hR⟩ := Finset.mem_filter.mp hv
      have hn : v ∉ T := fun h => (Finset.mem_sdiff.mp hv).2 (hT h)
      exact Finset.mem_filter.mpr ⟨hR,Finset.card_insert_of_notMem hn,Finset.subset_insert ..⟩
    · intro x hx y _ eq
      change insert x T = insert y T at eq
      have mem : x ∈ insert y T := by rw [← eq]; exact Finset.mem_insert_self x T
      exact (Finset.mem_insert.mp mem).resolve_right (fun h =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2 (hT h))
  change (lost.card:ℝ) ≤ _
  calc
    _ ≤ ((∑ T ∈ S.powerset, (bad T).card : ℕ):ℝ) := Nat.cast_le.mpr ((Finset.card_le_card sub).trans
      (Finset.card_biUnion_le ..))
    _ ≤ ∑ _T ∈ S.powerset, b := by
      rw [Nat.cast_sum]
      exact Finset.sum_le_sum (fun T ht => counts T (Finset.mem_powerset.mp ht))
    _ = _ := by simp [nsmul_eq_mul]

end DesignThresholds.Cascade
