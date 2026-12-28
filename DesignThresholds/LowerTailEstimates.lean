module

public import DesignThresholds.Targets
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Uniform subcritical estimates for the second-moment bound in Theorem 1. -/

open Filter Topology

namespace DesignThresholds

private theorem inv_survival_le_exp {p : ℝ} (hp : p < 1) (k : ℕ) :
    ((1-p)^k)⁻¹ ≤ Real.exp (k*p/(1-p)) := by
  have hx : 0 < 1-p := sub_pos.mpr hp
  have h := Real.one_sub_inv_le_log_of_pos hx
  have hl : -Real.log (1-p) ≤ p/(1-p) := by
    rw [le_div_iff₀ hx]
    have h' := mul_le_mul_of_nonneg_right h hx.le
    rw [sub_mul, inv_mul_cancel₀ hx.ne'] at h'
    linarith
  rw [← Real.exp_log hx, ← Real.exp_natCast_mul, ← Real.exp_neg, Real.exp_le_exp,
    Real.exp_log hx, neg_mul_eq_mul_neg, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)

/-- Uniformly below the lower threshold, the reciprocal expected isolation count and the
pair-correlation error have arbitrarily small sum. `F` counts faces, `D` bounds the size
of a face star, and `C` bounds the intersection of two distinct stars. -/
theorem lowerTail_estimate {s r : ℕ} (hs : 1 ≤ s) {psi c b err : ℝ} (hpsi : 0 < psi)
    (hpr : psi < r) (hc : 0 < c) (hb : 0 < b) (herr : 0 < err) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (F D C : ℕ) (p : ℝ), 0 ≤ p → p ≤ rate s n c (r - psi) →
      b * (n : ℝ)^r ≤ F → (D : ℝ) ≤ (n : ℝ)^s/c → (C : ℝ) ≤ (n : ℝ)^(s-1) →
      p < 1 ∧ 1/((F : ℝ)*(1-p)^D) + ((1-p)^C)⁻¹ - 1 ≤ err := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  let k := c*((r : ℝ)-psi)
  have hk : 0 < k := mul_pos hc (sub_pos.mpr hpr)
  have hr : 0 < (r : ℝ) := lt_trans hpsi hpr
  have hlog : Tendsto (fun n : ℕ => Real.log n / (n : ℝ)) atTop (𝓝 0) := by
    have H := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using H
  have hsmall : Tendsto (fun n : ℕ => k*(Real.log n / (n : ℝ))) atTop (𝓝 0) := by
    simpa using hlog.const_mul k
  have hterm₁ : Tendsto (fun n : ℕ => Real.exp ((-psi/2)*Real.log n)/b) atTop (𝓝 0) := by
    have h := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop_of_neg
      (show -psi/2 < 0 by linarith)
    simpa using (Real.tendsto_exp_atBot.comp h).div_const b
  have hterm₂ : Tendsto (fun n : ℕ => Real.exp (2*(k*(Real.log n / (n : ℝ))))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.continuousAt.tendsto.comp (hsmall.const_mul 2))
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop 1, hsmall.eventually_lt_const (show 0 < psi/(2*r) by positivity),
    hterm₁.eventually_lt_const (show 0 < err/2 by positivity),
    hterm₂.eventually_lt_const (show 1 < 1+err/2 by linarith)] with n hn hsmalln h1 h2
  intro F D C p hp hrate hF hD hC
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hln := Real.log_nonneg hn1
  have hpow : 1 ≤ (n : ℝ)^s := one_le_pow₀ hn1
  have hpow' : 0 < (n : ℝ)^s := by positivity
  have hpow'' : 0 < (n : ℝ)^(s+1) := by positivity
  change p ≤ k * Real.log n / (n : ℝ)^(s+1) at hrate
  have hps : p * (n : ℝ)^s ≤ k*(Real.log n/n) := by
    rw [← mul_div_assoc, le_div_iff₀ hn0]
    rw [le_div_iff₀ hpow'', pow_succ] at hrate
    linarith only [hrate]
  have hpδ : p < psi/(2*r) := lt_of_le_of_lt ((le_mul_of_one_le_right hp hpow).trans hps) hsmalln
  have hpδ' := (lt_div_iff₀ (show 0 < 2*(r : ℝ) by positivity)).mp hpδ
  have hphalf : p ≤ 1/2 := by nlinarith
  have hx : 0 < 1-p := by linarith
  have hdp : (D : ℝ)*p ≤ ((r : ℝ)-psi)*Real.log n := by
    calc
      _ ≤ ((n : ℝ)^(s+1)/c) * (k*Real.log n/(n : ℝ)^(s+1)) :=
        mul_le_mul hD hrate hp (by positivity)
      _ = _ := by dsimp [k]; field_simp
  have hcoef : (r : ℝ)-psi ≤ ((r : ℝ)-psi/2)*(1-p) := by nlinarith [mul_nonneg hp hpsi.le]
  have hDexp : ((1-p)^D)⁻¹ ≤ Real.exp (((r : ℝ)-psi/2)*Real.log n) := by
    apply (inv_survival_le_exp (by linarith) D).trans
    rw [Real.exp_le_exp, div_le_iff₀ hx]
    linarith only [hdp, mul_le_mul_of_nonneg_right hcoef hln]
  have hcp : (C : ℝ)*p ≤ k*(Real.log n/n) := by
    rw [Nat.succ_sub_one] at hC
    exact (mul_le_mul_of_nonneg_right hC hp).trans (by simpa [mul_comm] using hps)
  have hCexp : ((1-p)^C)⁻¹ ≤ Real.exp (2*(k*(Real.log n/n))) := by
    apply (inv_survival_le_exp (by linarith) C).trans
    rw [Real.exp_le_exp, div_le_iff₀ hx]
    have hnn : 0 ≤ k*(Real.log n/n) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hphalf hnn]
  have hsplit : Real.exp (((r : ℝ)-psi/2)*Real.log n) =
      Real.exp ((-psi/2)*Real.log n)*(n : ℝ)^r := by
    rw [show ((r : ℝ)-psi/2)*Real.log n = (-psi/2)*Real.log n + (r : ℝ)*Real.log n by ring,
      Real.exp_add, Real.exp_natCast_mul, Real.exp_log hn0]
  have hF' : 0 < (F : ℝ) := lt_of_lt_of_le (by positivity) hF
  have hdiag : 1/((F : ℝ)*(1-p)^D) ≤ Real.exp ((-psi/2)*Real.log n)/b := by
    rw [one_div, mul_inv_rev, ← div_eq_mul_inv, div_le_div_iff₀ hF' hb]
    rw [hsplit] at hDexp
    calc
      _ ≤ (Real.exp ((-psi/2)*Real.log n)*(n : ℝ)^r)*b := mul_le_mul_of_nonneg_right hDexp hb.le
      _ = Real.exp ((-psi/2)*Real.log n)*(b*(n : ℝ)^r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hF (Real.exp_pos _).le
  exact ⟨by linarith, by linarith only [hdiag, hCexp, h1, h2]⟩

end DesignThresholds
