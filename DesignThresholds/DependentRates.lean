module

public import DesignThresholds.DependentInput
public import DesignThresholds.UpperSampleBudget

@[expose] public section

/-! Compare the dependent parameters across ordinary link orders and pay for
the precover, bulk, role and arm source arrays from a common auxiliary rate. -/
noncomputable section
namespace DesignThresholds.Dependent
open Filter
open scoped Topology

theorem smaller_order (j s : ℕ) (spos : 0<s) {K τ : ℝ} (kp : 0≤K) (tp : 0<τ) :
    ∀ᶠ n : ℕ in atTop, let m := n-j
      0<m ∧ Real.log n≤2*Real.log m ∧
      K*Real.log n/(n:ℝ)^s≤(2*K)*Real.log m/(m:ℝ)^s ∧
      (n:ℝ)^(s-1)≤(τ/4)*(n:ℝ)^s ∧
      ∀ C : ℝ,0≤C → auxiliaryRate s m C≤auxiliaryRate s n (3*2^s*C) := by
  have tend : Tendsto (fun n : ℕ=>n-j) atTop atTop := tendsto_atTop.mpr (fun k=>by
    filter_upwards [eventually_ge_atTop (k+j)] with n yes;omega)
  have logs := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [tend.eventually (logs.eventually_ge_atTop 2),tend.eventually_ge_atTop 2,
    eventually_ge_atTop (2*j),tendsto_natCast_atTop_atTop.eventually_ge_atTop (4/τ),
    Bulk.tendsto_bulkScale.eventually_ge_atTop 1] with n big m2 high enough scale
  let m := n-j
  have mpos : 0<m := by omega
  have mp : 0<(m:ℝ) := Nat.cast_pos.mpr mpos
  have np : 0<(n:ℝ) := Nat.cast_pos.mpr (by omega)
  have mn : (m:ℝ)≤n := Nat.cast_le.mpr (Nat.sub_le ..)
  have high' : (n:ℝ)≤2*m := by exact_mod_cast (show n≤2*m by dsimp [m];omega)
  have up : (n:ℝ)≤(m:ℝ)^2 := by nlinarith only [high',mul_nonneg mp.le (sub_nonneg.mpr (show 2≤(m:ℝ) by exact_mod_cast m2))]
  have close : Real.log n≤2*Real.log m := (Real.log_le_log np up).trans_eq (by rw [Real.log_pow];norm_num)
  have lm : 2≤Real.log (m:ℝ) := big
  have lp : 0<Real.log (m:ℝ) := by linarith only [lm]
  have lpos : 0<Real.log (Real.log m) := Real.log_pos (by linarith only [lm])
  have mono := Real.log_le_log mp mn
  have dn := Real.sqrt_pos_of_pos (lpos.trans_le (Real.log_le_log lp mono))
  have dm := Real.sqrt_pos_of_pos lpos
  have ll : Real.log (Real.log n) ≤ 2*Real.log (Real.log m) := (Real.log_le_log (lp.trans_le mono)
    (show Real.log n≤(Real.log m)^2 by nlinarith only [close,mul_nonneg lp.le (sub_nonneg.mpr lm)])).trans_eq
      (by rw [Real.log_pow];norm_num)
  have sqrt : Real.sqrt (Real.log (Real.log n))≤2*Real.sqrt (Real.log (Real.log m)) := by
    apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    nlinarith only [ll,Real.sq_sqrt lpos.le,lpos]
  have div : Real.log m/Real.sqrt (Real.log (Real.log m))≤2*(Real.log n/Real.sqrt (Real.log (Real.log n))) := by
    rw [←mul_div_assoc,div_le_div_iff₀ dm dn]
    nlinarith only [mul_le_mul_of_nonneg_left sqrt lp.le,mul_le_mul_of_nonneg_right mono dm.le]
  have dscale : (Bulk.bulkScale m:ℝ)≤3*(Bulk.bulkScale n:ℝ) := by
    have low : Real.log n/Real.sqrt (Real.log (Real.log n))≤(Bulk.bulkScale n:ℝ) := Nat.le_ceil _
    have high := Nat.ceil_lt_add_one (div_nonneg lp.le dm.le)
    change (Bulk.bulkScale m:ℝ)<_ at high
    linarith only [high,div,low,scale]
  have mns := pow_le_pow_left₀ mp.le mn s
  have npos := pow_pos np s
  have mpositive := pow_pos mp s
  refine ⟨mpos,close,?_,?_,?_⟩
  · apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left close kp) npos.le).trans
    rw [←mul_assoc,mul_comm K 2]
    exact div_le_div_of_nonneg_left (by positivity) mpositive mns
  · have pw : (n:ℝ)^s=(n:ℝ)^(s-1)*n := by
      conv_lhs => rw [show s=s-1+1 by omega,pow_succ]
    rw [pw]
    have tiny := (div_le_iff₀ tp).mp enough
    nlinarith only [mul_le_mul_of_nonneg_left tiny (pow_nonneg np.le (s-1))]
  · intro C cn
    unfold auxiliaryRate
    rw [div_le_div_iff₀ mpositive npos]
    have power := pow_le_pow_left₀ np.le high' s
    rw [mul_pow] at power
    calc C*↑(Bulk.bulkScale m)*(n:ℝ)^s ≤ C*(3*↑(Bulk.bulkScale n))*(2^s*(m:ℝ)^s) := by gcongr
         _ = _ := by ring

theorem source_budget (s ids d M : ℕ) {rate bulk pre : ℝ} (rn : 0≤rate) (bn : 0≤bulk) (pn : 0≤pre) :
    ∃ C > (0:ℝ),∀ᶠ n : ℕ in atTop, auxiliaryRate s n pre+ids*(rate/(n:ℝ)^s)+d*M*ArmLists.listCount n*((n:ℝ)^s)⁻¹+
      auxiliaryRate s n bulk≤auxiliaryRate s n C := by
  let C := pre+ids*rate+d*M+bulk+1
  refine ⟨C,by dsimp [C];positivity,?_⟩
  filter_upwards [ArmLists.scale_small (ε:=1) zero_lt_one,Bulk.tendsto_bulkScale.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)]
    with n size big npos
  have positive : 0<(n:ℝ)^s := pow_pos (Nat.cast_pos.mpr npos) s
  unfold auxiliaryRate
  apply le_of_mul_le_mul_right (a:=(n:ℝ)^s) _ positive
  have one := mul_le_mul_of_nonneg_left big (show 0≤(ids:ℝ)*rate by positivity)
  have lists := mul_le_mul_of_nonneg_left size.1 (show 0≤(d:ℝ)*M by positivity)
  dsimp [C]
  field_simp
  linarith only [one,lists,big]

end DesignThresholds.Dependent
