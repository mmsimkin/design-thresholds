module

public import DesignThresholds.Monotone
public import DesignThresholds.VariableConcentration

@[expose] public section

/-! Exponential tails for bounded differences on the finite Bernoulli host. -/
noncomputable section
namespace DesignThresholds.Bernoulli
variable {E : Type*} [DecidableEq E]

private theorem expect_constant_rate (Q : Finset E) (p : ℝ) (X : Finset E → ℝ) :
    VariableBernoulli.expect Q (fun _ => p) X = expect Q p X := by
  simp [VariableBernoulli.expect, VariableBernoulli.weight, expect, weight]

/-- Bound the moment generating function after averaging successive fresh bits. The
coordinate envelope is deterministic and need only hold for subhosts of `Q`. -/
theorem bounded_differences_mgf (Q : Finset E) {p t : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (X : Finset E → ℝ) (c : E → ℝ)
    (osc : ∀ e ∈ Q, ∀ H ⊆ Q, |X (insert e H)-X H| ≤ c e) (small : ∀ e ∈ Q, |t| *c e ≤ 1) :
    expect Q p (fun H => Real.exp (t*X H)) ≤ Real.exp (t*expect Q p X + ∑ e ∈ Q, (t*c e)^2) := by
  simpa only [expect_constant_rate] using VariableBernoulli.bounded_differences_mgf
    Q (w := fun _ => p) (fun _ _ => hp) (fun _ _ => hp') X c osc small

/-- Two-sided bounded-differences tail with a free tilt `t ≥ 0`. -/
theorem bounded_differences_tail (Q : Finset E) {p t : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : 0 ≤ t)
    (X : Finset E → ℝ) (c : E → ℝ) (z : ℝ) (osc : ∀ e ∈ Q, ∀ H ⊆ Q, |X (insert e H)-X H| ≤ c e)
    (small : ∀ e ∈ Q, t*c e ≤ 1) :
    prob Q p (fun H => z ≤ |X H - expect Q p X|) ≤ 2*Real.exp ((∑ e ∈ Q, (t*c e)^2) -t*z) := by
  classical
  simpa only [VariableBernoulli.prob, expect_constant_rate, expect_indicator] using
    VariableBernoulli.bounded_differences_tail Q (w := fun _ => p) (fun _ _ => hp)
      (fun _ _ => hp') ht X c z osc small

end DesignThresholds.Bernoulli
