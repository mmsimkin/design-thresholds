module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
§5.1 of the manuscript. These are algebraic implications, not the entropy estimates.
The two errors are separate, so subsequent lemmas can track finite error budgets.
-/
namespace DesignThresholds.Shared

/-- Proposition 7, after pinning k requests. Here L = log D, v = log (1/u),
z = ℓ/D, B = N - m and h is the log size of the remaining family.
No term proportional to k L survives. -/
theorem pin_cost {m k d L v u z h a B e₁ e₂ : ℝ}
    (lower : m * (L - d + 1) - e₁ - k * (L + v) - 2 * u * z ≤ h)
    (upper : h ≤ (m - k) * (L - d + 1) - a * (z - B - k) + e₂) :
    (a - 2 * u) * z ≤ (v + d - 1 + a) * k + a * B + e₁ + e₂ := by
  linarith only [lower, upper]

/-- Convert the cancellation to the form used for the support bound. -/
theorem lost_support {m k d L v u z h a B e₁ e₂ budget : ℝ}
    (lower : m * (L - d + 1) - e₁ - k * (L + v) - 2 * u * z ≤ h)
    (upper : h ≤ (m - k) * (L - d + 1) - a * (z - B - k) + e₂)
    (ha : 0 < a - 2 * u)
    (errors : a * B + e₁ + e₂ ≤ (a - 2 * u) * budget) :
    z ≤ budget + (v + d - 1 + a) / (a - 2 * u) * k := by
  rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ ha]
  linarith only [pin_cost lower upper, errors]

end DesignThresholds.Shared
