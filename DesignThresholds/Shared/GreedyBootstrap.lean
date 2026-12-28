module

public import DesignThresholds.Shared.GreedyTrajectory

@[expose] public section

/-! Closing the prospective stopping-time induction at fixed accuracy. -/
noncomputable section
namespace DesignThresholds.Shared.Greedy

/-- The pre-stop recurrence controls every prefix, including a prospective crossing. -/
theorem tracking_until (err target : ℕ → ℝ) {N u : ℕ} {B C : ℝ}
    (hN : 0 < N) (hu : u ≤ N) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (room : ∀ j ≤ u, B * Real.exp C ≤ target j)
    (rec : ∀ j ≤ u, (∀ i < j, err i ≤ target i) →
      err j ≤ B + C/N * ∑ i ∈ Finset.range j, err i) :
    ∀ j ≤ u, err j ≤ B * Real.exp C := by
  have reaches (j : ℕ) (hj : j ≤ u) :
      err j ≤ B + C/N * ∑ i ∈ Finset.range j, err i := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      apply rec j hj
      intro i h
      exact (tracking_prefix err hN ((h.le.trans hj).trans hu) hB hC
        (fun x hx => ih x (hx.trans_lt h) (hx.trans (h.le.trans hj)))).trans (room i (h.le.trans hj))
  exact fun j hj => tracking_prefix err hN (hj.trans hu) hB hC (fun i hi => reaches i (hi.trans hj))

/-- Choose the initial error and martingale tolerance before the host.
The same tolerance controls c log N and the initial degrees. -/
theorem choose_tracking_accuracy (k : ℕ) {b C : ℝ} (hb : 0 < b) (hC : 0 ≤ C) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (D c : ℝ), 0 < D → 0 ≤ c →
      c * Real.log N ≤ ρ*D →
      (ρ*D + ρ*D + C*c + (k:ℝ)^2*D/N) * Real.exp C ≤ b*D := by
  let ρ := b / ((3+C)*Real.exp C)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  obtain ⟨N₀,h₀⟩ := exists_nat_ge (max (Real.exp 1) ((k:ℝ)^2/ρ))
  refine ⟨ρ,hρ,N₀,?_⟩
  intro N hN D c hD hc hscale
  have lower := h₀.trans (Nat.cast_le.mpr hN)
  have hl : Real.exp 1 ≤ (N:ℝ) := (le_max_left _ _).trans lower
  have hn := (Real.exp_pos 1).trans_le hl
  have hlog : 1 ≤ Real.log N := (Real.le_log_iff_exp_le hn).mpr hl
  have hcap := (le_mul_of_one_le_right hc hlog).trans hscale
  have heuler : (k:ℝ)^2*D/N ≤ ρ*D := by
    rw [div_le_iff₀ hn]
    have hk := (div_le_iff₀ hρ).mp ((le_max_right _ _).trans lower)
    nlinarith only [mul_le_mul_of_nonneg_right hk hD.le]
  have eq : ((3+C)*Real.exp C)*ρ = b := by dsimp [ρ]; field_simp
  calc
    _ ≤ ((3+C)*ρ*D)*Real.exp C := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
      linarith only [mul_le_mul_of_nonneg_left hcap hC,heuler]
    _ = (((3+C)*Real.exp C)*ρ)*D := by ring
    _ = _ := by rw [eq]

/-- Curve lower bound while at least γN slots remain. -/
theorem predicted_lower {N u j k : ℕ} (hN : 0 < N) (hj : j ≤ u)
    {D γ : ℝ} (hD : 0 ≤ D) (hγ : 0 ≤ γ) (hu : (u:ℝ) ≤ (1-γ)*N) :
    D*γ^k ≤ predicted N k D j := by
  apply mul_le_mul_of_nonneg_left _ hD
  apply pow_le_pow_left₀ hγ
  rw [le_div_iff₀ (Nat.cast_pos.mpr hN)]
  linarith only [(Nat.cast_le.mpr hj : (j:ℝ) ≤ u),hu]

end DesignThresholds.Shared.Greedy
