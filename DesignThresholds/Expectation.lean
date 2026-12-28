module

public import DesignThresholds.Bernoulli
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Finite expectations and squared-deviation bounds for Bernoulli sampling. -/
noncomputable section
namespace DesignThresholds.Bernoulli

variable {E I : Type*} [DecidableEq E]

/-- Expectation of a statistic of a Bernoulli subset of Q. -/
def expect (Q : Finset E) (p : ℝ) (X : Finset E → ℝ) : ℝ :=
  ∑ H ∈ Q.powerset, weight Q H p * X H

theorem expect_const (Q : Finset E) (p a : ℝ) : expect Q p (fun _ => a) = a := by
  simp [expect, ← Finset.sum_mul, sum_weight]

theorem expect_add (Q : Finset E) (p : ℝ) (X Y : Finset E → ℝ) :
    expect Q p (fun H => X H + Y H) = expect Q p X + expect Q p Y := by
  simp [expect, mul_add, Finset.sum_add_distrib]

theorem weight_nonneg {Q H : Finset E} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    0 ≤ weight Q H p := mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _)

theorem expect_mono (Q : Finset E) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {X Y : Finset E → ℝ} (h : ∀ H ⊆ Q, X H ≤ Y H) : expect Q p X ≤ expect Q p Y :=
  Finset.sum_le_sum (fun H hh => mul_le_mul_of_nonneg_left (h H (Finset.mem_powerset.mp hh))
    (weight_nonneg hp hp'))

theorem expect_sub (Q : Finset E) (p : ℝ) (X Y : Finset E → ℝ) :
    expect Q p (fun H => X H - Y H) = expect Q p X - expect Q p Y := by
  simp [expect, mul_sub, Finset.sum_sub_distrib]

theorem expect_const_mul (Q : Finset E) (p a : ℝ) (X : Finset E → ℝ) :
    expect Q p (fun H => a * X H) = a * expect Q p X := by
  simp [expect, Finset.mul_sum, mul_left_comm]

theorem expect_mul_const (Q : Finset E) (p : ℝ) (X : Finset E → ℝ) (a : ℝ) :
    expect Q p (fun H => X H * a) = expect Q p X * a := by
  simpa only [mul_comm _ a] using expect_const_mul Q p a X

theorem expect_sum (Q : Finset E) (p : ℝ) (G : Finset I) (X : I → Finset E → ℝ) :
    expect Q p (fun H => ∑ i ∈ G, X i H) = ∑ i ∈ G, expect Q p (X i) := by
  simp only [expect, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem expect_indicator (Q : Finset E) (p : ℝ) (event : Finset E → Prop)
    [DecidablePred event] : expect Q p (fun H => if event H then 1 else 0) = prob Q p event := by
  classical
  simp [expect, prob, Finset.sum_filter, mul_ite]
  exact Finset.sum_congr rfl (fun H _ => by by_cases h : event H <;> simp [h])

/-- Finite Markov bound for an arbitrary bad event on which the statistic exceeds a floor. -/
theorem event_bound (Q : Finset E) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (event : Finset E → Prop) (X : Finset E → ℝ) (a : ℝ) (hn : ∀ H ⊆ Q, 0 ≤ X H)
    (he : ∀ H ⊆ Q, event H → a ≤ X H) : a * prob Q p event ≤ expect Q p X := by
  classical
  rw [← expect_indicator, ← expect_const_mul]
  refine expect_mono Q hp hp' (fun H hH => ?_)
  by_cases h : event H
  · simpa [h] using he H hH h
  · simpa [h] using hn H hH

/-- Squared deviations give the finite Chebyshev bound, including at threshold zero. -/
theorem squared_deviation_bound (Q : Finset E) {p t : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ht : 0 ≤ t) (X : Finset E → ℝ) (a : ℝ) :
    t ^ 2 * prob Q p (fun H => t ≤ |X H - a|) ≤ expect Q p (fun H => (X H - a) ^ 2) := by
  classical
  rw [← expect_indicator, ← expect_const_mul]
  unfold expect
  apply Finset.sum_le_sum
  intro H _
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pow_nonneg hp _) (pow_nonneg (sub_nonneg.mpr hp') _))
  dsimp only
  split_ifs with h
  · simpa [sq_abs] using pow_le_pow_left₀ ht h 2
  · simp [sq_nonneg]

/-- Event inclusion on the actual host subsets bounds their Bernoulli masses. -/
theorem prob_mono_event {E : Type*} [DecidableEq E] {host : Finset E} {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) {A B : Finset E → Prop}
    (imp : ∀ H ⊆ host, A H → B H) : prob host p A ≤ prob host p B := by
  classical
  rw [← expect_indicator, ← expect_indicator]
  apply expect_mono host hp hp'
  intro H hH
  by_cases ha : A H
  · simp [ha, imp H hH ha]
  · by_cases hb : B H <;> simp [ha,hb]

end DesignThresholds.Bernoulli
