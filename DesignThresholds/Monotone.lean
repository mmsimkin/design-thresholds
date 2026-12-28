module

public import DesignThresholds.Expectation
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section

/-! Monotonicity in the sampling parameter for the project's finite Bernoulli law. -/
noncomputable section
namespace DesignThresholds.Bernoulli
variable {E : Type*} [DecidableEq E]

theorem expect_insert {Q : Finset E} {e : E} (he : e ∉ Q) (p : ℝ) (X : Finset E → ℝ) :
    expect (insert e Q) p X =
      (1-p) * expect Q p X + p * expect Q p (fun H => X (insert e H)) := by
  unfold expect
  rw [Finset.sum_powerset_insert he, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun H hH => ?_
    have hn : e ∉ H := fun h => he (Finset.mem_powerset.mp hH h)
    rw [weight, weight, Finset.insert_sdiff_of_notMem _ hn,
      Finset.card_insert_of_notMem (fun h => he (Finset.mem_sdiff.mp h).1), pow_succ]
    ring
  · refine Finset.sum_congr rfl fun H hH => ?_
    have hn : e ∉ H := fun h => he (Finset.mem_powerset.mp hH h)
    rw [weight, weight, Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem he,
      Finset.card_insert_of_notMem hn, pow_succ]
    ring

theorem expect_mono_param (Q : Finset E) {p t : ℝ} (hp : 0 ≤ p) (hpt : p ≤ t) (ht : t ≤ 1)
    (X : Finset E → ℝ) (hm : Monotone X) : expect Q p X ≤ expect Q t X := by
  induction Q using Finset.induction_on generalizing X with
  | empty => simp [expect, weight]
  | @insert e Q he ih =>
    rw [expect_insert he, expect_insert he]
    have h0 := ih X hm
    have h1 := ih (fun H => X (insert e H)) (fun _ _ h => hm (Finset.insert_subset_insert _ h))
    have hdiff := expect_mono Q (hp.trans hpt) ht
      (fun H _ => hm (Finset.subset_insert e H))
    have hmix := mul_nonneg (sub_nonneg.mpr hpt) (sub_nonneg.mpr hdiff)
    linarith only [hmix, mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr (hpt.trans ht)),
      mul_le_mul_of_nonneg_left h1 hp]

theorem prob_mono_param (Q : Finset E) {p t : ℝ} (hp : 0 ≤ p) (hpt : p ≤ t) (ht : t ≤ 1)
    {A : Finset E → Prop} (hm : ∀ H H', H ⊆ H' → A H → A H') :
    prob Q p A ≤ prob Q t A := by
  classical
  rw [← expect_indicator, ← expect_indicator]
  apply expect_mono_param _ hp hpt ht
  intro H H' h
  by_cases hA : A H
  · simp [hA, hm H H' h hA]
  · simp [hA]; positivity

end DesignThresholds.Bernoulli
