module

public import DesignThresholds.Expectation
public import DesignThresholds.Isolation
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! The isolation obstruction, in finite form before any limit in the order. -/
noncomputable section
namespace DesignThresholds
open Bernoulli

variable {V : Type*} [DecidableEq V]

/-- The physical isolation second moment already rules out positive minimum
degree on the tested faces. -/
theorem no_isolated_prob_le_secondMoment {Q A : Finset (Finset V)} {D C : ℕ}
    (hA : A.Nonempty)
    (degrees : ∀ e ∈ A, (star Q e).card = D)
    (codegrees : ∀ e ∈ A, ∀ f ∈ A, e ≠ f → (star Q (e ∪ f)).card ≤ C)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) :
    prob Q p ((fun H => ∀e∈A,0<degree H e)) ≤
      1 / (A.card * (1-p)^D) + ((1-p)^C)⁻¹ - 1 := by
  classical
  let X := fun (e : Finset V) (H : Finset (Finset V)) =>
    if degree H e = 0 then (1 : ℝ) else 0
  let count := fun H => ∑ e ∈ A, X e H
  let a := (1-p)^D
  let b := ((1-p)^C)⁻¹
  let μ := A.card * a
  have hp1 : 0 < 1-p := sub_pos.mpr hp'
  have hμ : 0 < μ := mul_pos (Nat.cast_pos.mpr hA.card_pos) (pow_pos hp1 _)
  have hsingle (e) (he : e ∈ A) : expect Q p (X e) = a := by
    unfold X a
    rw [expect_indicator, prob_isolated, degrees e he]
  have hmean : expect Q p count = μ := by
    dsimp only [count]
    rw [expect_sum, Finset.sum_congr rfl (fun e he => hsingle e he)]
    simp [μ, nsmul_eq_mul]
  have hpair (e) (he : e ∈ A) (f) (hf : f ∈ A) :
      expect Q p (fun H => X e H * X f H) ≤ (if f = e then a else 0) + a^2 * b := by
    by_cases h : f = e
    · subst f
      have heq : (fun H => X e H * X e H) = X e := by
        funext H
        by_cases hzero : degree H e = 0 <;> simp [X, hzero]
      rw [heq, hsingle e he, ite_eq_left rfl]
      exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (pow_nonneg hp1.le _)))
    rw [ite_eq_right h, zero_add]
    have heq : (fun H => X e H * X f H) =
        (fun H => if degree H e = 0 ∧ degree H f = 0 then (1 : ℝ) else 0) := by
      funext H
      by_cases he0 : degree H e = 0 <;> by_cases hf0 : degree H f = 0 <;> simp [X, he0, hf0]
    rw [heq, expect_indicator, prob_two_isolated, degrees e he, degrees f hf]
    have hov : (star Q (e ∪ f)).card ≤ D := by
      rw [← degrees e he, ← star_inter]
      exact Finset.card_le_card Finset.inter_subset_left
    rw [pow_sub₀ _ hp1.ne' (by omega), pow_add]
    dsimp only [a, b]
    rw [sq]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pow_nonneg hp1.le _) (pow_nonneg hp1.le _))
    exact (inv_le_inv₀ (pow_pos hp1 _) (pow_pos hp1 _)).mpr
      (pow_le_pow_of_le_one hp1.le (by linarith) (codegrees e he f hf (Ne.symm h)))
  have hm2 : expect Q p (fun H => count H ^ 2) ≤ μ + μ^2*b := by
    have heq : (fun H => count H^2) =
        (fun H => ∑ e ∈ A, ∑ f ∈ A, X e H * X f H) := by
      funext H
      simp only [count, sq, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      exact Finset.sum_congr rfl fun f _ => mul_comm _ _
    rw [heq, expect_sum]
    calc
      _ ≤ ∑ e ∈ A, ∑ f ∈ A, ((if f = e then a else 0) + a^2*b) := by
        refine Finset.sum_le_sum fun e he => ?_
        rw [expect_sum]
        exact Finset.sum_le_sum fun f hf => hpair e he f hf
      _ = μ + μ^2*b := by
        simp [Finset.sum_add_distrib, Finset.sum_ite_eq', nsmul_eq_mul, μ]
        ring
  have hcenter : expect Q p (fun H => (count H - μ)^2) ≤ μ + μ^2*b - μ^2 := by
    have heq : (fun H => (count H - μ)^2) =
        (fun H => count H^2 - (2*μ)*count H + μ^2) := by funext H; ring
    rw [heq, expect_add, expect_sub, expect_const_mul, hmean, expect_const]
    linarith only [hm2]
  have hvanish (H) (h : (fun H => ∀e∈A,0<degree H e) H) : count H = 0 := by
    refine Finset.sum_eq_zero (fun e he => ?_)
    exact ite_eq_right (h e he).ne'
  have hbound : prob Q p ((fun H => ∀e∈A,0<degree H e)) * μ^2 ≤ expect Q p (fun H => (count H-μ)^2) := by
    rw [← expect_indicator, ← expect_mul_const]
    apply expect_mono Q hp hp'.le
    intro H _
    by_cases h : ∀e∈A,0<degree H e
    · rw [ite_eq_left h,hvanish H h];simp
    · simp [h, sq_nonneg]
  change prob Q p ((fun H => ∀e∈A,0<degree H e)) ≤ 1 / μ + b - 1
  refine ((le_div_iff₀ (sq_pos_of_pos hμ)).mpr (hbound.trans hcenter)).trans_eq ?_
  field_simp [hμ.ne']

/-- Finite second-moment bound for the probability of a design with positive demand.
Every tested face has D extensions. Distinct tested faces share at most C.
The tested family may be any nonempty subset of the required faces. -/
theorem solvable_prob_le_secondMoment {Q F A : Finset (Finset V)} {D C lam : ℕ}
    (hA : A.Nonempty) (hAF : A ⊆ F) (hlam : 0 < lam)
    (degrees : ∀ e ∈ A, (star Q e).card = D)
    (codegrees : ∀ e ∈ A, ∀ f ∈ A, e ≠ f → (star Q (e ∪ f)).card ≤ C)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p < 1) :
    prob Q p (Solvable F lam) ≤
      1 / (A.card * (1-p)^D) + ((1-p)^C)⁻¹ - 1 := by
  apply (prob_mono_event hp hp'.le (fun H _ (h : Solvable F lam H) e he=>
    hlam.trans_le (min_degree_of_solvable h e (hAF he)))).trans
  exact no_isolated_prob_le_secondMoment hA degrees codegrees hp hp'

end DesignThresholds
