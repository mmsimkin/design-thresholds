module

public import DesignThresholds.WindowScale
public import DesignThresholds.WindowStars

@[expose] public section

/-! The binomial lower tail, with its leading coefficient, through every
fixed additive point of the sharp window. -/
noncomputable section
namespace DesignThresholds.Process
open Finset Filter Asymptotics
open scoped Topology

theorem log_survival {p : ℝ} (small : p≤1/2) :
    -(2*p^2)≤Real.log (1-p)+p ∧ Real.log (1-p)+p≤0 := by
  have pos : 0<1-p := by linarith only [small]
  have low := mul_le_mul_of_nonneg_right (Real.one_sub_inv_le_log_of_pos pos) pos.le
  rw [sub_mul,inv_mul_cancel₀ pos.ne'] at low
  have compare : -(2*p^2)*(1-p)≤ -p^2 := by nlinarith only [mul_le_mul_of_nonneg_right small (sq_nonneg p)]
  constructor
  · apply le_of_mul_le_mul_right (a:=1-p) _ pos
    nlinarith only [low,compare]
  · linarith only [Real.log_le_sub_one_of_pos pos]

theorem WindowScale.survival {D : ℕ→ℕ} {p : ℕ→ℝ} {r k : ℕ} {x : ℝ}
    (h : WindowScale D p (windowMean r k x)) :
    Tendsto (fun n : ℕ=>(n:ℝ)^r*(Real.log n)^k*(1-p n)^(D n)) atTop (𝓝 (Real.exp (-x))) := by
  have nearly : Tendsto (fun n=>(D n:ℝ)*(Real.log (1-p n)+p n)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun n=>(-2:ℝ)*(D n*p n^2)) (h:=fun _=>(0:ℝ))
      (by simpa using h.second.const_mul (-2:ℝ)) tendsto_const_nhds
    · filter_upwards [h.rate_zero.eventually_le_const (by norm_num : (0:ℝ)<1/2)] with n half
      linarith only [mul_le_mul_of_nonneg_left (log_survival half).1 (Nat.cast_nonneg (D n))]
    · filter_upwards [h.rate_zero.eventually_le_const (by norm_num : (0:ℝ)<1/2)] with n half
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (log_survival half).2
  have sum := Real.continuous_exp.continuousAt.tendsto.comp ((nearly.sub h.first).sub_const x)
  simp only [sub_zero,zero_sub] at sum
  apply sum.congr'
  filter_upwards [h.rate_zero.eventually_lt_const zero_lt_one,eventually_ge_atTop (2:ℕ)] with n hp hn
  have n1 : 1<(n:ℝ) := by exact_mod_cast (by omega : 1<n)
  have lg := Real.log_pos n1
  dsimp only [windowMean,Function.comp_apply]
  rw [show (D n:ℝ)*(Real.log (1-p n)+p n)-((D n:ℝ)*p n-((r:ℝ)*Real.log n+k*Real.log (Real.log n)+x))-x=
    (r:ℝ)*Real.log n+(k:ℝ)*Real.log (Real.log n)+(D n:ℝ)*Real.log (1-p n) by ring,
    Real.exp_add,Real.exp_add,Real.exp_natCast_mul,Real.exp_natCast_mul,Real.exp_natCast_mul,
    Real.exp_log (zero_lt_one.trans n1),Real.exp_log lg,Real.exp_log (sub_pos.mpr hp)]

theorem WindowScale.atom {D : ℕ→ℕ} {p : ℕ→ℝ} {r k : ℕ} {x : ℝ}
    (h : WindowScale D p (windowMean r k x)) (j : ℕ) :
    Tendsto (fun n : ℕ=>(n:ℝ)^r*(Real.log n)^k*((D n).choose j:ℝ)*p n^j*(1-p n)^(D n-j)/(Real.log n)^j)
      atTop (𝓝 (Real.exp (-x)*r^j/j.factorial)) := by
  have lg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ratio : Tendsto (fun n : ℕ=>(D n:ℝ)*p n/Real.log n) atTop (𝓝 (r:ℝ)) := by
    have v := (h.first.div_atTop lg).add (window_relative r k x)
    simpa only [Function.comp_apply,zero_add,←add_div,sub_add_cancel] using v
  have choose := (isEquivalent_iff_tendsto_one (v:=fun n : ℕ=>(n:ℝ)^j/j.factorial)
    ((eventually_ge_atTop (1:ℕ)).mono fun n hn=>by
      have : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
      positivity)).mp (isEquivalent_choose j)
  have unit : Tendsto (fun n=>1-p n) atTop (𝓝 1) := by simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub h.rate_zero
  have tend := (((h.survival.mul (choose.comp h.extensions)).mul (ratio.pow j)).div (unit.pow j) (by simp)).div_const (j.factorial:ℝ)
  simp only [one_pow,mul_one,div_one] at tend
  apply tend.congr'
  filter_upwards [h.extensions.eventually_ge_atTop (max j 1),h.rate_zero.eventually_lt_const zero_lt_one,
    lg.eventually_gt_atTop 0] with n large small logpos
  have Dpos : 0<(D n:ℝ) := by exact_mod_cast (show 0<D n by omega)
  have nz := (sub_pos.mpr small).ne'
  change 0<Real.log n at logpos
  dsimp only [Pi.div_apply,Function.comp_apply]
  rw [pow_sub₀ _ nz (by omega : j≤D n),div_pow,mul_pow]
  field_simp [nz,Dpos.ne',logpos.ne']

theorem WindowScale.binomial_small {D : ℕ→ℕ} {p : ℕ→ℝ} {r k : ℕ} {x : ℝ}
    (h : WindowScale D p (windowMean r k x)) :
    Tendsto (fun n : ℕ=>(n:ℝ)^r*binomialSmall (D n) (k+1) (p n)) atTop
      (𝓝 (Real.exp (-x)*r^k/k.factorial)) := by
  let a (j n : ℕ) := (n:ℝ)^r*((D n).choose j:ℝ)*p n^j*(1-p n)^(D n-j)
  have lg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have small (j : ℕ) (lt : j<k) : Tendsto (a j) atTop (𝓝 0) := by
    have grow := (tendsto_pow_atTop (α:=ℝ) (n:=k-j) (by omega)).comp lg
    have vanish := (h.atom j).div_atTop grow
    apply vanish.congr'
    filter_upwards [lg.eventually_gt_atTop 0] with n pos
    change 0<Real.log n at pos
    dsimp only [a,Function.comp_apply]
    rw [pow_sub₀ _ pos.ne' lt.le]
    field_simp [pos.ne']
  have last : Tendsto (a k) atTop (𝓝 (Real.exp (-x)*r^k/k.factorial)) := by
    apply (h.atom k).congr'
    filter_upwards [lg.eventually_gt_atTop 0] with n pos
    change 0<Real.log n at pos
    dsimp only [a];field_simp [pos.ne']
  have earlier : Tendsto (fun n=>∑j∈range k,a j n) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (range k) (fun j hj=>small j (mem_range.mp hj))
  have all := earlier.add last
  simp only [zero_add] at all
  apply all.congr
  intro n
  simp [binomialSmall,sum_range_succ,mul_add,mul_sum,a,mul_assoc]

end DesignThresholds.Process
