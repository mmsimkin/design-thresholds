module

public import DesignThresholds.ArrivalGeometry
public import Mathlib.Analysis.SpecialFunctions.Choose

@[expose] public section

/-! Additive accuracy of the physical degree mean at the critical window. -/
noncomputable section
namespace DesignThresholds.Process
open Filter
open scoped Topology

def windowMean (r k : ℕ) (x : ℝ) (n : ℕ) := r*Real.log n + k*Real.log (Real.log n) + x
def windowRate (s r k : ℕ) (c x : ℝ) (n : ℕ) := c*windowMean r k x n/(n:ℝ)^s

structure WindowScale (D : ℕ→ℕ) (p M : ℕ→ℝ) : Prop where
  rate_zero : Tendsto p atTop (𝓝 0)
  nonnegative : ∀ᶠ n : ℕ in atTop,0≤p n
  extensions : Tendsto D atTop atTop
  first : Tendsto (fun n=>(D n:ℝ)*p n-M n) atTop (𝓝 0)
  second : Tendsto (fun n=>(D n:ℝ)*p n^2) atTop (𝓝 0)

theorem window_relative (r k : ℕ) (x : ℝ) : Tendsto (fun n : ℕ=>windowMean r k x n/Real.log n) atTop (𝓝 (r:ℝ)) := by
  have loggrow := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have rel := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp loggrow
  simp only [Function.comp_def,pow_one,one_mul,add_zero] at rel
  have small : Tendsto (fun n : ℕ=>x/Real.log n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop loggrow
  have normalized := (tendsto_const_nhds (x:=(r:ℝ))).add ((rel.const_mul (k:ℝ)).add small)
  simp only [mul_zero,add_zero] at normalized
  apply normalized.congr'
  filter_upwards [loggrow.eventually_gt_atTop 0] with n lg
  dsimp only [windowMean,Function.comp_def]
  change 0<Real.log n at lg
  field_simp;ring

theorem window_scale {r s : ℕ} (hr : 1≤r) (hs : 1≤s) (k : ℕ) (c x A : ℝ) (cp : 0<c) (D : ℕ→ℕ)
    (lower : ∀ᶠ n : ℕ in atTop,(n:ℝ)^s-A*(n:ℝ)^(s-1)≤c*D n)
    (upper : ∀ᶠ n : ℕ in atTop,c*D n≤(n:ℝ)^s) :
    WindowScale D (windowRate s r k c x) (windowMean r k x) := by
  let M := windowMean r k x
  let p := windowRate s r k c x
  have loggrow := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have relative := window_relative r k x
  have Mlarge : Tendsto M atTop atTop := by
    have grow := relative.pos_mul_atTop (show 0<(r:ℝ) by exact_mod_cast (show 0<r by omega)) loggrow
    apply grow.congr'
    filter_upwards [loggrow.eventually_gt_atTop 0] with n ln
    exact div_mul_cancel₀ _ ln.ne'
  have logNat (j : ℕ) : Tendsto (fun n : ℕ=>Real.log n^j/n) atTop (𝓝 0) := by
    simpa only [Function.comp_def,one_mul,add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 j one_ne_zero).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have normalized (j : ℕ) : Tendsto (fun n=>(M n)^j/n) atTop (𝓝 0) := by
    have bound := (relative.pow j).mul (logNat j)
    simp only [mul_zero] at bound
    apply bound.congr'
    filter_upwards [loggrow.eventually_gt_atTop 0] with n ln
    change 0<Real.log n at ln
    dsimp only [M];rw [div_pow];field_simp [ln.ne']
  have facts : ∀ᶠ n : ℕ in atTop,1≤(n:ℝ) ∧ 0≤M n ∧ 0≤p n ∧ (n:ℝ)≤(n:ℝ)^s := by
    filter_upwards [Mlarge.eventually_ge_atTop 0,eventually_ge_atTop (1:ℕ)] with n mean hn
    have n1 : 1≤(n:ℝ) := Nat.one_le_cast.mpr hn
    exact ⟨n1,mean,div_nonneg (mul_nonneg cp.le mean) (pow_nonneg (Nat.cast_nonneg _) _),
      by simpa only [pow_one] using pow_le_pow_right₀ n1 hs⟩
  have mz : Tendsto (fun n=>M n/(n:ℝ)) atTop (𝓝 0) := by simpa using normalized 1
  have rate : Tendsto p atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (f:=p) (tendsto_const_nhds (x:=(0:ℝ)))
      (by simpa using mz.const_mul c) (facts.mono (fun n h=>h.2.2.1))
    filter_upwards [facts] with n h
    simpa [p,windowRate,M,mul_div_assoc] using mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left h.2.1 (zero_lt_one.trans_le h.1) h.2.2.2) cp.le
  have gap : ∀ᶠ n : ℕ in atTop, -(A*(M n/n))≤(D n:ℝ)*p n-M n ∧ (D n:ℝ)*p n-M n≤0 := by
    filter_upwards [facts,lower,upper] with n h low high
    have np := zero_lt_one.trans_le h.1
    have scale : (n:ℝ)^(s-1)*n=(n:ℝ)^s := by rw [←pow_succ,show s-1+1=s by omega]
    have id : (n:ℝ)^s*p n=c*M n := by dsimp only [p,windowRate,M];field_simp
    have left := mul_le_mul_of_nonneg_right low h.2.2.1
    have right := mul_le_mul_of_nonneg_right high h.2.2.1
    have reduce : (n:ℝ)^(s-1)*p n=c*(M n/n) := by
      rw [←mul_div_assoc,eq_div_iff np.ne'];nlinarith only [id,congrArg (fun z : ℝ=>z*p n) scale]
    obtain ⟨a,b⟩ : c*(-(A*(M n/n)))≤c*((D n:ℝ)*p n-M n) ∧ c*((D n:ℝ)*p n-M n)≤c*0 := by
      constructor <;> nlinarith only [left,right,id,congrArg (fun z : ℝ=>A*z) reduce]
    exact ⟨le_of_mul_le_mul_left a cp,le_of_mul_le_mul_left b cp⟩
  have first : Tendsto (fun n=>(D n:ℝ)*p n-M n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using (mz.const_mul A).neg) tendsto_const_nhds
      (gap.mono fun _ h=>h.1) (gap.mono fun _ h=>h.2)
  have Dlarge : Tendsto (fun n=>(D n:ℝ)) atTop atTop := by
    have grow := Mlarge.atTop_add first
    apply tendsto_atTop_mono' _ _ grow
    filter_upwards [rate.eventually_le_const (show (0:ℝ)<1 by norm_num)] with n one
    linarith only [mul_le_mul_of_nonneg_left one (Nat.cast_nonneg (D n))]
  refine ⟨rate,facts.mono (fun _ h=>h.2.2.1),?_,first,?_⟩
  · rw [tendsto_atTop] at Dlarge ⊢
    intro m;simpa using Dlarge (m:ℝ)
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _=>(0:ℝ)) tendsto_const_nhds
      (by simpa using (normalized 2).const_mul c) (Eventually.of_forall (fun n=>by positivity))
    filter_upwards [facts,gap] with n h g
    have np := zero_lt_one.trans_le h.1
    have rateBound : p n≤c*(M n/n) := by
      rw [←mul_div_assoc];exact div_le_div_of_nonneg_left (mul_nonneg cp.le h.2.1) np h.2.2.2
    have mmax : (D n:ℝ)*p n≤M n := sub_nonpos.mp g.2
    nlinarith only [mul_le_mul mmax rateBound h.2.2.1 h.2.1,show M n*(c*(M n/n))=c*(M n^2/n) by ring]

end DesignThresholds.Process
