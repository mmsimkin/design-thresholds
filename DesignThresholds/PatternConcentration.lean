module

public import DesignThresholds.BoundedDifferences
public import DesignThresholds.FreshSteps

@[expose] public section

/-! Exact expectation and simultaneous finite pattern-count estimates in §7. -/
noncomputable section
namespace DesignThresholds
namespace Bernoulli
variable {E T : Type*} [DecidableEq E]

/-- Inclusion of an entire fixed coordinate set. The identity holds also at `p=0,1`. -/
theorem prob_contains {Q R : Finset E} (p : ℝ) (hR : R ⊆ Q) :
    prob Q p (R ⊆ ·) = p^R.card := by
  classical
  rw [← expect_indicator, ← Finset.union_sdiff_of_subset hR, expect_union _ _ Finset.disjoint_sdiff]
  calc
    _ = expect R p (fun H => if H = R then 1 else 0) := by
      apply expect_congr
      intro H hH
      rw [← expect_const (Q \ R) p (if H = R then 1 else 0)]
      apply expect_congr
      intro K hK
      have eq : R ⊆ H ∪ K ↔ H = R := by
        constructor
        · intro h
          apply Finset.Subset.antisymm hH
          intro e he
          exact (Finset.mem_union.mp (h he)).resolve_right (fun h => (Finset.mem_sdiff.mp (hK h)).2 he)
        · rintro rfl; exact Finset.subset_union_left
      simp only [eq]
    _ = _ := by simp [expect, weight, mul_ite]

/-- The finite union bound over a fixed list of tests. -/
theorem prob_exists_le_sum (Q : Finset E) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (S : Finset T) (A : T → Finset E → Prop) :
    prob Q p (fun H => ∃ t ∈ S, A t H) ≤ ∑ t ∈ S, prob Q p (A t) := by
  classical
  simp_rw [← expect_indicator]
  rw [← expect_sum]
  apply expect_mono Q hp hp'
  intro H _
  by_cases h : ∃ t ∈ S, A t H
  · rw [ite_eq_left h]
    obtain ⟨a, ha, good⟩ := h
    have hh := Finset.single_le_sum (s := S) (f := fun t => if A t H then (1:ℝ) else 0)
      (fun i _ => by split_ifs <;> norm_num) ha
    simpa [good] using hh
  · rw [ite_eq_right h]
    exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)

end Bernoulli

namespace Pattern
variable {E A T : Type*} [DecidableEq E]

/-- A labelled assignment counts once when all its required faces are sampled. -/
def count (tested : Finset A) (req : A → Finset E) (H : Finset E) : ℕ :=
  (tested.filter (fun a => req a ⊆ H)).card

theorem expected_count (Q : Finset E) (tested : Finset A) (req : A → Finset E) (p : ℝ) {l : ℕ}
    (inside : ∀ a ∈ tested, req a ⊆ Q) (size : ∀ a ∈ tested, (req a).card = l) :
    Bernoulli.expect Q p (fun H => (count tested req H : ℝ)) = p^l*tested.card := by
  classical
  have eq (H : Finset E) : (count tested req H : ℝ) = ∑ a ∈ tested, if req a ⊆ H then 1 else 0 := by
    simp [count]
  simp_rw [eq]
  rw [Bernoulli.expect_sum]
  calc
    _ = ∑ _a ∈ tested, p^l := Finset.sum_congr rfl (fun a ha => by
      rw [Bernoulli.expect_indicator, Bernoulli.prob_contains _ (inside a ha),size a ha])
    _ = _ := by simp [nsmul_eq_mul,mul_comm]

/-- One changed face can affect only the assignments in the test that require it. -/
theorem count_difference (tested : Finset A) (req : A → Finset E) (H : Finset E) (e : E) :
    |(count tested req (insert e H) : ℝ) - count tested req H| ≤ ((tested.filter (e ∈ req ·)).card : ℝ) := by
  classical
  let live := tested.filter (fun a => req a ⊆ H)
  let next := tested.filter (fun a => req a ⊆ insert e H)
  have sub : live ⊆ next := by
    intro a ha
    obtain ⟨ha, hs⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨ha, hs.trans (Finset.subset_insert ..)⟩
  have extra : next \ live ⊆ tested.filter (e ∈ req ·) := by
    intro a ha
    obtain ⟨ha, hn⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨ha, hx⟩ := Finset.mem_filter.mp ha
    refine Finset.mem_filter.mpr ⟨ha, ?_⟩
    by_contra nope
    apply hn (Finset.mem_filter.mpr ⟨ha, ?_⟩)
    intro f hf
    exact (Finset.mem_insert.mp (hx hf)).resolve_left (fun eq => nope (eq ▸ hf))
  change |(next.card : ℝ)-live.card| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (Finset.card_le_card sub))), ← Nat.cast_sub (Finset.card_le_card sub),
    ← Finset.card_sdiff_of_subset sub]
  exact Nat.cast_le.mpr (Finset.card_le_card extra)

/-- A single probability bound for every candidate test in `tests`, including the
one chosen after observing the sample. `c` bounds physical-face loads in the full
assignment universe; all tested subfamilies inherit that bound. -/
theorem simultaneous (Q : Finset E) (A₀ : Finset A) (req : A → Finset E) (tests : Finset T)
    (tested : T → Finset A) (c : E → ℝ) {l : ℕ} {p t z : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : 0 ≤ t) (sub : ∀ i ∈ tests, tested i ⊆ A₀)
    (inside : ∀ a ∈ A₀, req a ⊆ Q) (size : ∀ a ∈ A₀, (req a).card = l)
    (load : ∀ e ∈ Q, ((A₀.filter (e ∈ req ·)).card : ℝ) ≤ c e) (tilt : ∀ e ∈ Q, t*c e ≤ 1) :
    Bernoulli.prob Q p (fun H => ∃ i ∈ tests, z ≤ |(count (tested i) req H : ℝ) - p^l*(tested i).card|) ≤
      tests.card * (2*Real.exp ((∑ e ∈ Q, (t*c e)^2)-t*z)) := by
  apply (Bernoulli.prob_exists_le_sum Q hp hp' tests _).trans
  rw [← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro i hi
  let S := tested i
  have hmean := expected_count Q S req p (fun a h => inside a (sub i hi h)) (fun a h => size a (sub i hi h))
  change Bernoulli.prob Q p (fun H => z ≤ |(count S req H : ℝ)-p^l*S.card|) ≤ _
  rw [← hmean]
  apply Bernoulli.bounded_differences_tail _ hp hp' ht _ _ _ _ tilt
  intro e he H _
  have hin := Finset.filter_subset_filter (e ∈ req ·) (sub i hi)
  exact (count_difference S req H e).trans ((Nat.cast_le.mpr (Finset.card_le_card hin)).trans (load e he))

/-- Simultaneously test membership of two projections in arbitrary families of allowed
values. The families can then be chosen after the sample is observed. The number of
possible pairs of tests is `2^(|values₁|+|values₂|)`, including empty coordinate sets. -/
theorem two_tests {X Y : Type*} [DecidableEq X] [DecidableEq Y] (Q : Finset E) (A₀ : Finset A) (req : A → Finset E)
    (values₁ : Finset X) (values₂ : Finset Y) (proj₁ : A → X) (proj₂ : A → Y) (c : E → ℝ)
    {l : ℕ} {p t z : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : 0 ≤ t)
    (inside : ∀ a ∈ A₀, req a ⊆ Q) (size : ∀ a ∈ A₀, (req a).card = l)
    (load : ∀ e ∈ Q, ((A₀.filter (e ∈ req ·)).card : ℝ) ≤ c e) (tilt : ∀ e ∈ Q, t*c e ≤ 1) :
    Bernoulli.prob Q p (fun H => ∃ S ⊆ values₁, ∃ T ⊆ values₂,
      let tested := A₀.filter (fun a => proj₁ a ∈ S ∧ proj₂ a ∈ T)
      z ≤ |(count tested req H : ℝ) - p^l*tested.card|) ≤
      (2 : ℝ)^(values₁.card+values₂.card) * (2*Real.exp ((∑ e ∈ Q, (t*c e)^2)-t*z)) := by
  let tests := values₁.powerset ×ˢ values₂.powerset
  let tested := fun P : Finset X × Finset Y => A₀.filter (fun a => proj₁ a ∈ P.1 ∧ proj₂ a ∈ P.2)
  have h := simultaneous (z := z) Q A₀ req tests tested c hp hp' ht (fun _ _ => Finset.filter_subset _ _)
    inside size load tilt
  simpa only [tests, Finset.mem_product, Finset.mem_powerset, Prod.exists, and_imp, Finset.card_product,
    Finset.card_powerset, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, tested,
    and_assoc, exists_prop, exists_and_left] using h

end Pattern
end DesignThresholds
