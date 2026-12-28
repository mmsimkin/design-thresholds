module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! A finite priority grid for the sharp fixed-cover entropy estimate of §5. -/
noncomputable section
namespace DesignThresholds.Shared.Entropy

/-- An upper bound for the sum of logs of a factorial by telescoping.
All arguments of the logarithm are positive, also at n = 0. -/
theorem sum_log_le (n : ℕ) :
    ∑ i ∈ Finset.range n, Real.log ((i:ℝ)+1) ≤ (n+1:ℝ)*Real.log (n+1)-n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    let a : ℝ := n+1
    have ha : 0 < a := by dsimp [a]; positivity
    have hb := Real.log_le_sub_one_of_pos (div_pos ha (by positivity : 0 < a+1))
    rw [Real.log_div ha.ne' (by positivity : (a+1) ≠ 0)] at hb
    have h := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ a+1)
    have hc : (a+1)*(a/(a+1)-1) = -1 := by field_simp; ring
    rw [hc] at h
    dsimp [a] at h
    linarith only [ih,h]

/-- The finite right-endpoint mean of log x lies at most (log(L+1)+1)/L
above its limiting value −1. -/
theorem grid_log_sum (L : ℕ) (hL : 0 < L) :
    ∑ j : Fin L, Real.log (((j.val:ℝ)+1)/L) ≤ -(L:ℝ) + Real.log (L+1) + 1 := by
  have h : 0 < (L:ℝ) := Nat.cast_pos.mpr hL
  have hlog (j : Fin L) : Real.log (((j.val:ℝ)+1)/L) = Real.log ((j.val:ℝ)+1) - Real.log L :=
    Real.log_div (by positivity) h.ne'
  simp_rw [hlog]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun j => Real.log ((j:ℝ)+1))]
  have bound := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < (L:ℝ)+1) h)
  rw [Real.log_div (by positivity) h.ne'] at bound
  have prod := mul_le_mul_of_nonneg_left bound h.le
  have eq : (L:ℝ)*(((L:ℝ)+1)/L-1) = 1 := by field_simp; ring
  rw [eq] at prod
  linarith only [sum_log_le L,prod]

/-- On the positive grid the tangent to log at 1 gives a full linear
penalty for missing support. The codegree error is uniform in its size. -/
theorem grid_point {D s θ : ℝ} (hD : 0 < D) (hs : 0 < s) (hθ : 0 ≤ θ)
    {L : ℕ} (j : Fin L) (k : ℕ) :
    Real.log (s * (((j.val:ℝ)+1)/L)^k + θ) ≤
      Real.log D + k * Real.log (((j.val:ℝ)+1)/L) -
        (1-s/D) + (θ/D)*(L:ℝ)^k := by
  have hL : 0 < (L:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
  let x := ((j.val:ℝ)+1)/L
  have hx : 0 < x := div_pos (by positivity) hL
  have hxL : (1:ℝ) ≤ x*L := by
    dsimp [x]
    rw [div_mul_cancel₀ _ hL.ne']
    linarith only [Nat.cast_nonneg (α := ℝ) j.val]
  have hpow : 1 ≤ x^k*(L:ℝ)^k := by rw [← mul_pow]; exact one_le_pow₀ hxL
  have hterm : θ / (D*x^k) ≤ (θ/D)*(L:ℝ)^k := by
    rw [div_le_iff₀ (mul_pos hD (pow_pos hx k))]
    calc
      _ ≤ θ * (x^k * (L:ℝ)^k) := le_mul_of_one_le_right hθ hpow
      _ = _ := by field_simp
  have hsum : 0 < s*x^k+θ := add_pos_of_pos_of_nonneg (mul_pos hs (pow_pos hx k)) hθ
  have bound := Real.log_le_sub_one_of_pos (div_pos hsum (mul_pos hD (pow_pos hx k)))
  rw [Real.log_div hsum.ne' (mul_pos hD (pow_pos hx k)).ne', Real.log_mul hD.ne' (pow_pos hx k).ne',
    Real.log_pow] at bound
  rw [add_div] at bound
  have hcancel : s*x^k/(D*x^k) = s/D := by field_simp
  rw [hcancel] at bound
  change Real.log (s*x^k+θ) ≤ Real.log D + k*Real.log x - (1-s/D) + θ/D*(L:ℝ)^k
  linarith only [bound,hterm]

/-- The finite grid estimate before choosing the grid or the codegree tolerance. -/
theorem grid_log_cap {D s θ : ℝ} (hD : 0 < D) (hs : 0 < s) (hθ : 0 ≤ θ)
    {L : ℕ} (hL : 0 < L) (k : ℕ) :
    (∑ j : Fin L, Real.log (s*(((j.val:ℝ)+1)/L)^k + θ)) / L ≤
      Real.log D - k - (1-s/D) + (k:ℝ)*(Real.log (L+1)+1)/L + (θ/D)*(L:ℝ)^k := by
  have bound := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin L))) (fun j _ => grid_point hD hs hθ j k)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at bound
  have lh : 0 < (L:ℝ) := Nat.cast_pos.mpr hL
  have bias := mul_le_mul_of_nonneg_left (grid_log_sum L hL) (Nat.cast_nonneg (α := ℝ) k)
  rw [div_le_iff₀ lh]
  rw [add_mul, add_mul, div_mul_cancel₀ _ lh.ne']
  linarith only [bound,bias]

open Filter Topology in
/-- Choose the resolution and codegree tolerance before the host and the
packing size. This makes the error uniform even for very small subfamilies. -/
theorem choose_grid (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, 0 < L ∧ ∃ τ : ℝ, 0 < τ ∧ ∀ t : ℝ, t ≤ τ →
      (k:ℝ)*(Real.log (L+1)+1)/L + t*(L:ℝ)^k ≤ ε := by
  have hlog := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hconst := (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2 + 1))
  have hlim : Tendsto (fun n : ℕ => (k:ℝ)*(Real.log n / n + (Real.log 2+1)/n))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using (hlog.add hconst).const_mul (k:ℝ)
  obtain ⟨L,hL,hsmall⟩ := ((eventually_ge_atTop 1).and
    (hlim.eventually_lt_const (show 0 < ε/2 by positivity))).exists
  have hpos : (0:ℝ) < L := by exact_mod_cast hL
  have h1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have llog : Real.log ((L:ℝ)+1) ≤ Real.log 2 + Real.log L := by
    rw [← Real.log_mul (by norm_num) hpos.ne']
    apply Real.log_le_log (by positivity)
    linarith only [h1]
  have hb : (k:ℝ)*(Real.log ((L:ℝ)+1)+1)/L ≤ ε/2 := by
    apply le_trans _ hsmall.le
    rw [← add_div, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hpos.le
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    linarith only [llog]
  refine ⟨L,hL,ε/2/(L:ℝ)^k,by positivity,?_⟩
  intro t ht
  have h := (le_div_iff₀ (pow_pos hpos k)).mp ht
  linarith only [hb,h]

end DesignThresholds.Shared.Entropy
