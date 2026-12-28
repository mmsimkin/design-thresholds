module

public import DesignThresholds.Shared.RestrictionProcess
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! Finite logarithmic loss and exponential confidence for the §5 restriction. -/
noncomputable section
namespace DesignThresholds.Shared.Restriction.Input

open Bernoulli
variable {E I : Type*} [DecidableEq E] [DecidableEq I]

/-- A uniform constant in the polynomial bound for a one-slot failure probability. -/
def failureConstant : ℝ := 136 + 720 * Real.exp 1

theorem Rates.error_le (b : Rates) : b.error ≤ failureConstant / b.h^4 := by
  have hh : 0 < b.h := by linarith only [b.hh]
  have fac5 := Real.pow_div_factorial_le_exp b.h hh.le 5
  have fac6 := Real.pow_div_factorial_le_exp b.h hh.le 6
  norm_num [Nat.factorial] at fac5 fac6
  have exp1 := Real.exp_pos 1
  unfold Rates.error
  apply max_le
  · rw [le_div_iff₀ (by positivity), Real.exp_neg]
    apply le_of_mul_le_mul_left (a := Real.exp b.h) _ (Real.exp_pos _)
    have cancel := mul_inv_cancel₀ (Real.exp_pos b.h).ne'
    unfold failureConstant
    calc
      _ = b.h^5 + Real.exp 1 * b.h^6 := by
        linear_combination (b.h^5 + Real.exp 1 * b.h^6) * cancel
      _ ≤ _ := by linarith only [fac5, mul_le_mul_of_nonneg_left fac6 exp1.le, Real.exp_pos b.h]
  · apply div_le_div_of_nonneg_right _ (pow_nonneg hh.le 4)
    unfold failureConstant
    linarith only [exp1]

private theorem good_log {h : ℝ} (hh : 4 ≤ h) : Real.exp (-4/h) ≤ (1-2/h) := by
  have hp : 0 < h := by linarith
  have hg : 0 < 1-2/h := sub_pos.mpr ((div_lt_one hp).mpr (by linarith))
  apply (Real.le_log_iff_exp_le hg).mp
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos hg)
  rw [le_sub_iff_add_le', ← one_div]
  have hsub : 0 < h-2 := by linarith
  field_simp [hp.ne', (ne_of_gt hsub), (ne_of_gt hg)]
  nlinarith

/-- Failure to retain the stated mass has probability at most exp(-z). All losses
are explicit and uniform in the input. The degree scale D = Λh⁸ is the manuscript's. -/
theorem mass_confidence (F : Input E I) (b : Rates) (hh : 4 ≤ b.h)
    (hD : b.degree = b.Λ*b.h^8) (degree : ∀ i, (F.pool i).card ≤ b.degree)
    (order : List I) (nd : order.Nodup) (covers : order.toFinset = F.slots)
    (z : ℝ) (hz : 0 ≤ z) :
    let loss := 4*F.slots.card/b.h + 8*Real.log b.h *
      ((F.slots.card * (failureConstant / b.h^4) + z)/Real.log 2 + 1)
    prob (F.original.biUnion id) b.p (fun H => ¬ F.reachesMass b
      (F.original.card * Real.exp (-loss)) H) ≤ Real.exp (-z) := by
  classical
  have hh0 : 0 < b.h := by linarith
  have logtwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have logh : 0 ≤ Real.log b.h := Real.log_nonneg (by linarith)
  let m := (F.slots.card : ℝ)
  let c := failureConstant/b.h^4
  let t := (m*c+z)/Real.log 2
  let k := ⌈t⌉₊
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hc : 0 ≤ c := by dsimp [c, failureConstant]; positivity
  have ht : 0 ≤ t := div_nonneg (add_nonneg (mul_nonneg hm hc) hz) logtwo.le
  have tk : t ≤ k := Nat.le_ceil _
  have kt : (k:ℝ) ≤ t + 1 := (Nat.ceil_lt_add_one ht).le
  let loss := 4*m/b.h + 8*Real.log b.h*(t+1)
  have hloss : Real.exp (-loss) ≤ b.goodFactor^F.slots.card * b.floorFactor^k := by
    have floor : b.floorFactor = (b.h^8)⁻¹ := by
      have hOne : 1 ≤ b.h^8 := one_le_pow₀ (by linarith)
      simp [Rates.floorFactor, hD, div_mul_eq_div_div, b.hΛ.ne', inv_le_one_of_one_le₀ hOne]
    have efloor : Real.exp (-(8*Real.log b.h)) = b.floorFactor := by
      rw [floor, Real.exp_neg]
      exact congrArg Inv.inv (by simpa [Real.exp_log hh0] using Real.exp_natCast_mul 8 (Real.log b.h))
    have cuts := mul_le_mul_of_nonneg_left kt (show 0 ≤ 8*Real.log b.h by positivity)
    calc
      _ ≤ Real.exp (m * (-4/b.h) + (k:ℝ)*(-(8*Real.log b.h))) := by
        apply Real.exp_le_exp.mpr
        dsimp [loss]; linarith only [cuts, show m*(-4/b.h) = -(4*m/b.h) by ring]
      _ = Real.exp (-4/b.h)^F.slots.card * b.floorFactor^k := by
        rw [Real.exp_add, show m = (F.slots.card:ℝ) by rfl, Real.exp_natCast_mul, Real.exp_natCast_mul, efloor]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le (good_log hh) _)
        (by rw [floor]; positivity)
  have maxProb := F.mass_tail b degree order nd covers k
  let bad := fun H => ¬ F.reachesMass b (F.original.card*Real.exp (-loss)) H
  have incl (H : Finset E) (hb : bad H) :
      ¬ F.reachesMass b (F.original.card * b.goodFactor^F.slots.card * b.floorFactor^k) H := by
    rintro ⟨Q, W, ne, run, mass⟩
    apply hb
    exact ⟨Q, W, ne, run, by
      rw [mul_assoc] at mass
      exact (mul_le_mul_of_nonneg_left hloss (Nat.cast_nonneg _)).trans mass⟩
  have δpos : 0 ≤ b.error := (by positivity : (0:ℝ) ≤ 16/b.h^4).trans (le_max_right _ _)
  have err : (1+b.error)^F.slots.card ≤ (2:ℝ)^k * Real.exp (-z) := by
    calc
      _ ≤ Real.exp b.error^F.slots.card := pow_le_pow_left₀ (by linarith)
        (by linarith only [Real.add_one_le_exp b.error]) _
      _ = Real.exp (m*b.error) := (Real.exp_natCast_mul _ _).symm
      _ ≤ Real.exp ((k:ℝ)*Real.log 2 - z) := by
        have h := (div_le_iff₀ logtwo).mp tk
        exact Real.exp_le_exp.mpr (by linarith only [h, mul_le_mul_of_nonneg_left b.error_le hm])
      _ = _ := by rw [sub_eq_add_neg, Real.exp_add, Real.exp_natCast_mul, Real.exp_log (by norm_num : (0:ℝ)<2)]
  change prob _ _ bad ≤ _
  apply le_of_mul_le_mul_left (a := (2:ℝ)^k) _ (by positivity)
  apply le_trans _ (maxProb.trans err)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← expect_indicator, ← expect_indicator]
  apply expect_mono _ b.hp.le b.hp'
  intro H _
  by_cases hb : bad H
  · simp [hb, incl H hb]
  · simp [hb]
    split_ifs <;> norm_num

end DesignThresholds.Shared.Restriction.Input
