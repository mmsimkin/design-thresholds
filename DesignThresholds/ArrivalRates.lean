module

public import DesignThresholds.ArrivalGeometry

@[expose] public section

/-! Rates for the exceptional low faces in the actual early and late levels. -/
noncomputable section
namespace DesignThresholds.Process
open Finset Bulk.Product Filter
open scoped Classical Topology

/-- Fixed threshold and tilt for one or more private stars, chosen before
the order, the pinned physical blocks and the categorical law. -/
theorem low_tilt {r : ℕ} (hr : 1≤r) :
    ∃ b t : ℝ, 0<b ∧ b<((r:ℝ)-1/32)/4 ∧ t≤0 ∧
    ∀ n : ℕ,1≤n → ∀ μ : ℝ, ((r:ℝ)-1/16)*Real.log n≤μ →
    Real.exp ((Real.exp t-1)*μ-t*(b*Real.log n)) ≤ (n:ℝ)^(-(r:ℝ)+1/8) := by
  have one : 1≤(r:ℝ) := by exact_mod_cast hr
  obtain ⟨θ,t,θp,tn,rate⟩ := available_tilt ((r:ℝ)-3/16) (1/8) (by linarith only [one]) (by norm_num)
  let b := min θ (((r:ℝ)-1/32)/8)
  have bp : 0<b := lt_min θp (by linarith only [one])
  refine ⟨b,t,bp,lt_of_le_of_lt (min_le_right ..) (by linarith only [one]),tn,?_⟩
  intro n hn μ mean
  have h := rate n hn μ (b*Real.log n) (by convert mean using 2; ring)
    (mul_le_mul_of_nonneg_right (min_le_left ..) (Real.log_nonneg (Nat.one_le_cast.mpr hn)))
  convert h using 2; ring

/-- After deleting a fixed number of blocks and a fixed multiple of the
physical codegree, the mean loses at most a fixed amount times log(n)/n. -/
theorem trimmed_mean {s : ℕ} (spos : 1≤s) (c A x : ℝ) (cp : 0<c) (xn : 0≤x)
    (slack : ℝ) (sp : 0<slack) (k l : ℕ) :
    ∀ᶠ n : ℕ in atTop,∀ D : ℕ, (n:ℝ)^s-A*(n:ℝ)^(s-1) ≤ c*D →
      (x-slack)*Real.log n ≤ ((D-k-l*n^(s-1):ℕ):ℝ)*DesignThresholds.rate s n c x := by
  obtain ⟨N,hN⟩ := exists_nat_ge ((A+c*(k+l))*x/slack)
  filter_upwards [eventually_ge_atTop (max 1 N)] with n hn
  have num : 1≤(n:ℝ) := by exact_mod_cast (by omega : 1≤n)
  have pos := zero_lt_one.trans_le num
  have a : (A+c*(k+l))*x ≤ slack*n := by
    rw [mul_comm slack,←div_le_iff₀ sp]
    exact hN.trans (Nat.cast_le.mpr (by omega))
  intro D lower
  let M := D-k-l*n^(s-1)
  have count : D≤M+k+l*n^(s-1) := by dsimp [M];omega
  have ct : (D:ℝ)≤M+k+l*(n:ℝ)^(s-1) := by exact_mod_cast count
  have pow1 : 1≤(n:ℝ)^(s-1) := one_le_pow₀ num
  have kh := mul_le_mul_of_nonneg_left pow1 (Nat.cast_nonneg (α:=ℝ) k)
  have residual : (n:ℝ)^s-(A+c*(k+l))*(n:ℝ)^(s-1) ≤ c*M := by
    nlinarith only [lower,mul_le_mul_of_nonneg_left ct cp.le,mul_le_mul_of_nonneg_left kh cp.le]
  have pred : (n:ℝ)^(s-1)*n=(n:ℝ)^s := by rw [←pow_succ,show s-1+1=s by omega]
  have pay := mul_le_mul_of_nonneg_right a (pow_nonneg pos.le (s-1))
  have fit : (x-slack)*(n:ℝ)^s ≤ c*M*x := by
    nlinarith only [mul_le_mul_of_nonneg_right residual xn,pay,congrArg (fun z : ℝ=>slack*z) pred]
  dsimp only [DesignThresholds.rate]
  change _≤(M:ℝ)*(_/_)
  rw [←mul_div_assoc,le_div_iff₀ (pow_pos pos _)]
  linarith only [mul_le_mul_of_nonneg_right fit (Real.log_nonneg num)]

end DesignThresholds.Process
