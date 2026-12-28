module

public import DesignThresholds.Robust
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

/-! Removing a packing of physical blocks preserves ordinary divisibility and partite balance. -/
namespace DesignThresholds.Robust
variable {V : Type*} [DecidableEq V]

private theorem sum_degree (A Y : Finset (Finset V)) :
    ∑ e ∈ A, degree Y e = ∑ t ∈ Y, (A.filter (· ⊆ t)).card := by
  simp only [degree, Finset.card_filter]
  rw [Finset.sum_comm]

theorem ordinaryDivisible_degree {n q r : ℕ} {Y : Finset (Finset (Fin n))}
    (hY : Y ⊆ ordinary n q) : OrdinaryDivisible q r n (degree Y) := by
  intro i hi I hI
  rw [sum_degree]
  apply Finset.dvd_sum
  intro t ht
  have hIcard := mem_ordinary.mp hI
  have htcard := mem_ordinary.mp (hY ht)
  by_cases hIt : I ⊆ t
  · have heq : (star (ordinary n r) I).filter (· ⊆ t) = star (t.powersetCard r) I := by
      ext e
      simp [star, Finset.mem_powersetCard, and_comm, and_assoc, and_left_comm]
    rw [heq, card_star_powersetCard _ _ hIt (by omega), hIcard, htcard]
  · have hnone : (star (ordinary n r) I).filter (· ⊆ t) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨he, het⟩ := Finset.mem_filter.mp he
      exact hIt ((Finset.mem_filter.mp he).2.trans het)
    simp [hnone]

private theorem slice_count {q n : ℕ} {I t : Finset (Fin q × Fin n)} (ht : t ∈ partite q n q)
    (S : Finset (Fin q)) (hI : I.image Prod.fst ⊆ S) :
    ((star ((partite q n S.card).filter (fun f => f.image Prod.fst = S)) I).filter
      (· ⊆ t)).card = if I ⊆ t then 1 else 0 := by
  let slice := t.filter (fun x => x.1 ∈ S)
  have hinj := Finset.injOn_of_card_image_eq ((mem_partite.mp ht).2.trans (mem_partite.mp ht).1.symm)
  have him : t.image Prod.fst = Finset.univ := Finset.eq_univ_of_card _ (by simpa using (mem_partite.mp ht).2)
  have hparts : slice.image Prod.fst = S := by
    ext i
    constructor
    · intro hi
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      exact (Finset.mem_filter.mp hx).2
    · intro hi
      have ht' : i ∈ t.image Prod.fst := him ▸ Finset.mem_univ i
      obtain ⟨x, hx, h⟩ := Finset.mem_image.mp ht'
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, h ▸ hi⟩, h⟩
  have hsize : slice.card = S.card := by
    rw [← hparts, Finset.card_image_of_injOn (hinj.mono (Finset.filter_subset ..))]
  split_ifs with hIt
  · apply Finset.card_eq_one.mpr
    refine ⟨slice, ?_⟩
    ext f
    simp only [star, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨⟨hf, hp⟩, _⟩, hft⟩
      apply Finset.eq_of_subset_of_card_le _ (hsize.trans (mem_partite.mp hf).1.symm).le
      intro x hx
      exact Finset.mem_filter.mpr ⟨hft hx, hp ▸ Finset.mem_image_of_mem Prod.fst hx⟩
    · rintro rfl
      exact ⟨⟨⟨mem_partite.mpr ⟨hsize, congrArg Finset.card hparts⟩, hparts⟩, fun x hx =>
        Finset.mem_filter.mpr ⟨hIt hx, hI (Finset.mem_image_of_mem Prod.fst hx)⟩⟩, Finset.filter_subset ..⟩
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro f hf
    obtain ⟨hf, hft⟩ := Finset.mem_filter.mp hf
    exact hIt ((Finset.mem_filter.mp hf).2.trans hft)

/-- Every full block through I contributes exactly once to each incident type. -/
theorem projection_degree {q n : ℕ} {Y : Finset (Finset (Fin q × Fin n))} (hY : Y ⊆ partite q n q)
    (S : Finset (Fin q)) (I : Finset (Fin q × Fin n)) (hI : I.image Prod.fst ⊆ S) :
    projection (degree Y) S I = degree Y I := by
  rw [projection, sum_degree]
  unfold degree
  rw [Finset.card_filter (I ⊆ ·) Y]
  exact Finset.sum_congr rfl fun t ht => slice_count (hY ht) S hI

theorem balanced_degree {q r n : ℕ} {Y : Finset (Finset (Fin q × Fin n))} (hY : Y ⊆ partite q n q) :
    Balanced q r n (degree Y) := by
  intro _ _ I _ S _ T _ hs ht
  rw [projection_degree hY _ _ hs, projection_degree hY _ _ ht]

/-- Remove a packing in the current ordinary demand, keeping every divisibility test. -/
theorem ordinaryDivisible_sub_degree {n q r : ℕ} {Y : Finset (Finset (Fin n))}
    {m : Finset (Fin n) → ℕ} (hm : OrdinaryDivisible q r n m) (hY : Y ⊆ ordinary n q)
    (hfit : ∀ e ∈ ordinary n r, degree Y e ≤ m e) :
    OrdinaryDivisible q r n (fun e => m e - degree Y e) := by
  intro i hi I hI
  rw [Finset.sum_tsub_distrib (star (ordinary n r) I) (fun e he => hfit e (Finset.mem_filter.mp he).1)]
  exact Nat.dvd_sub (hm i hi I hI) (ordinaryDivisible_degree hY i hi I hI)

/-- Subtraction preserves every partite balance test for nonnegative residual demands. -/
theorem balanced_sub_degree {n q r : ℕ} {Y : Finset (Finset (Fin q × Fin n))}
    {m : Finset (Fin q × Fin n) → ℕ} (hm : Balanced q r n m) (hY : Y ⊆ partite q n q)
    (hfit : ∀ e ∈ partite q n r, degree Y e ≤ m e) :
    Balanced q r n (fun e => m e - degree Y e) := by
  have sub (S : Finset (Fin q)) (hS : S ∈ ordinary q r) (I : Finset (Fin q × Fin n)) :
      projection (fun e => m e - degree Y e) S I = projection m S I - projection (degree Y) S I := by
    apply Finset.sum_tsub_distrib
    intro e he
    have hmem := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
    rw [mem_ordinary.mp hS] at hmem
    exact hfit e hmem
  intro i hi I hI S hS T hT hs ht
  rw [sub S hS, sub T hT, hm i hi I hI S hS T hT hs ht,
    projection_degree hY _ _ hs, projection_degree hY _ _ ht]
end DesignThresholds.Robust
