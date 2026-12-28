module

public import DesignThresholds.Shared.RestrictionMass
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-! The exact probability of fewer than two hits and the resulting large-group
weight estimate for one step of the random restriction in §5. -/
noncomputable section
namespace DesignThresholds.Bernoulli

variable {E : Type*} [DecidableEq E]

private theorem few_indicator (A H : Finset E) :
    (if (H ∩ A).card ≤ 1 then 1 else 0 : ℝ) = (if Disjoint H A then 1 else 0) +
      ∑ x ∈ A, ((if Disjoint H (A.erase x) then 1 else 0) - (if Disjoint H A then 1 else 0)) := by
  simp only [Finset.disjoint_iff_inter_eq_empty, Finset.inter_erase, Finset.erase_eq_empty_iff]
  by_cases he : H ∩ A = ∅
  · simp [he]
  by_cases hs : (H ∩ A).card = 1
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hs
    have hA : x ∈ A := (Finset.mem_inter.mp (hx ▸ Finset.mem_singleton_self x : x ∈ H ∩ A)).2
    simp [hx, hA]
  · have hc : (H ∩ A).card ≠ 0 := fun h => he (Finset.card_eq_zero.mp h)
    have hlarge : ¬ (H ∩ A).card ≤ 1 := by omega
    have hn (x : E) : H ∩ A ≠ {x} := fun h => hs (by simp [h])
    simp [hlarge, he, hn]

/-- Exact two-term binomial tail on an arbitrary prescribed symbol set. -/
theorem prob_at_most_one {Q A : Finset E} (p : ℝ) (ha : A ⊆ Q) :
    prob Q p (fun H => (H ∩ A).card ≤ 1) =
      (1-p)^A.card + (A.card : ℝ) * p * (1-p)^(A.card-1) := by
  classical
  rw [← expect_indicator]
  simp_rw [few_indicator, expect_add, expect_sum, expect_sub, expect_indicator]
  rw [prob_avoid p ha]
  congr 1
  calc
    _ = ∑ _ ∈ A, p * (1-p)^(A.card-1) := by
      apply Finset.sum_congr rfl
      intro x hx
      simp only [prob_avoid p ((Finset.erase_subset x A).trans ha), Finset.card_erase_of_mem hx]
      have hc : 0 < A.card := Finset.card_pos.mpr ⟨x, hx⟩
      have he : (1-p)^A.card = (1-p)^(A.card-1) * (1-p) := by
        conv_lhs => rw [show A.card = (A.card-1)+1 by omega, pow_succ]
      rw [he]
      ring
    _ = _ := by simp [mul_assoc]

private theorem pow_miss_le_exp {p : ℝ} (hp' : p ≤ 1) (n : ℕ) :
    (1-p)^n ≤ Real.exp (-(p*n)) := by
  rw [show -(p*(n : ℝ)) = (n : ℝ) * (-p) by ring, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (sub_nonneg.mpr hp') (by linarith only [Real.add_one_le_exp (-p)]) n

/-- Uniform large-group failure estimate at mean size p|A| ≥ h ≥ 1. -/
theorem prob_at_most_one_le {Q A : Finset E} {p h : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha : A ⊆ Q) (hh : 1 ≤ h) (hlarge : h ≤ p * A.card) :
    prob Q p (fun H => (H ∩ A).card ≤ 1) ≤ (1 + Real.exp 1 * h) * Real.exp (-h) := by
  rw [prob_at_most_one p ha]
  have hcard : 0 < A.card := by
    by_contra! hc
    rw [Nat.le_zero.mp hc] at hlarge
    simp at hlarge
    linarith
  let b := p * A.card
  have hb : h ≤ b := hlarge
  have h₀ : (1-p)^A.card ≤ Real.exp (-h) :=
    (pow_miss_le_exp hp' A.card).trans (Real.exp_le_exp.mpr (neg_le_neg hlarge))
  have h₁ : (1-p)^(A.card-1) ≤ Real.exp 1 * Real.exp (-b) := by
    apply (pow_miss_le_exp hp' (A.card-1)).trans
    rw [← Real.exp_add, Real.exp_le_exp, Nat.cast_sub hcard]
    simp only [Nat.cast_one]
    dsimp [b]
    linarith
  have ratio : b ≤ h * Real.exp (b-h) := by
    have hn := Real.add_one_le_exp (b-h)
    have hd := mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hb)
    linarith only [mul_le_mul_of_nonneg_left hn (show 0 ≤ h by linarith only [hh]), hd]
  have h₂ := mul_le_mul_of_nonneg_right ratio (Real.exp_pos (-b)).le
  rw [mul_assoc h, ← Real.exp_add, show b-h + -b = -h by ring] at h₂
  have hx := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ b from mul_nonneg hp (Nat.cast_nonneg _))
  have hy := mul_le_mul_of_nonneg_left h₂ (Real.exp_pos 1).le
  change (1-p)^A.card + (A.card : ℝ)*p*(1-p)^(A.card-1) ≤ _
  dsimp [b] at hx hy
  linarith only [h₀, hx, hy]

end DesignThresholds.Bernoulli

namespace DesignThresholds.Shared.Restriction

open Bernoulli

variable {E I : Type*} [DecidableEq E]

/-- Input weight discarded among the large groups that receive at most one hit. -/
def largeLoss (G : Finset I) (A : I → Finset E) (w : I → ℝ) (H : Finset E) : ℝ :=
  ∑ i ∈ G, (w i * (A i).card) * (if (H ∩ A i).card ≤ 1 then 1 else 0)

/-- Markov's inequality at the paper's threshold Z/h, keeping the exponential term. -/
theorem large_failure {Q : Finset E} {p h Z : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hh : 1 ≤ h)
    (hz : 0 < Z) (G : Finset I) (A : I → Finset E) (w : I → ℝ)
    (ha : ∀ i ∈ G, A i ⊆ Q) (hw : ∀ i ∈ G, 0 ≤ w i)
    (large : ∀ i ∈ G, h ≤ p * (A i).card) (hZ : groupMass G A w ≤ Z) :
    prob Q p (fun H => Z ≤ h * largeLoss G A w H) ≤ h * (1 + Real.exp 1 * h) * Real.exp (-h) := by
  let c := (1 + Real.exp 1 * h) * Real.exp (-h)
  have hh0 : 0 ≤ h := by linarith
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have mean : expect Q p (largeLoss G A w) ≤ c * Z := by
    calc
      _ ≤ c * groupMass G A w := by
        unfold largeLoss groupMass
        rw [expect_sum, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i hi
        rw [expect_const_mul, expect_indicator, mul_comm c]
        exact mul_le_mul_of_nonneg_left (prob_at_most_one_le hp hp' (ha i hi) hh (large i hi))
          (mul_nonneg (hw i hi) (Nat.cast_nonneg _))
      _ ≤ _ := mul_le_mul_of_nonneg_left hZ hc
  let bad := fun H => Z ≤ h * largeLoss G A w H
  have hm := event_bound Q hp hp' bad (fun H => h * largeLoss G A w H) Z (by
    intro H _
    apply mul_nonneg hh0
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (mul_nonneg (hw i hi) (Nat.cast_nonneg _)) (by split_ifs <;> norm_num))
    (fun _ _ hH => hH)
  rw [expect_const_mul] at hm
  apply le_of_mul_le_mul_left (a := Z) _ hz
  have h₂ := mul_le_mul_of_nonneg_left mean hh0
  change Z * prob Q p bad ≤ _
  dsimp [c] at h₂
  linarith only [hm, h₂]

end DesignThresholds.Shared.Restriction
