module

public import DesignThresholds.BulkScale
public import DesignThresholds.Targets

@[expose] public section

/-! Explicit categorical rates on physical blocks in the ordinary packing. -/
noncomputable section
open Filter
namespace DesignThresholds.Bulk.Ordinary

def auxiliaryRate (s n : ℕ) (C : ℝ) := C*bulkScale n/(n:ℝ)^s
def ordinaryScale (D : ℝ) := D-D^(3/4:ℝ)/2
def pivotRate (s n lam d : ℕ) (ξ : ℝ) := (bulkScale n:ℝ)^(1-ξ/2)/(2*lam*d*(n:ℝ)^s)

structure Rates (s r n lam d : ℕ) (a ψ ξ Cw ε A : ℝ) : Prop where
  main : 0 ≤ rate s n s.factorial (r+a+ψ) ∧ rate s n s.factorial (r+a+ψ) ≤ 1
  aux : 0 ≤ auxiliaryRate s n (Cw+1) ∧ auxiliaryRate s n (Cw+1) ≤ 1
  ordinary : 0 ≤ ordinaryScale (bulkScale n)
  pivot : 0 ≤ pivotRate s n lam d ξ
  budget : ordinaryScale (bulkScale n)*(Cw/(n:ℝ)^s)+(d*lam:ℕ)*pivotRate s n lam d ξ ≤ auxiliaryRate s n (Cw+1)
  available : (r+a+ψ/2)*Real.log n ≤ (1-ε)*(n:ℝ)^s/s.factorial*
    (rate s n s.factorial (r+a+ψ)*(1-auxiliaryRate s n (Cw+1)))
  star : (n:ℝ)^s*(rate s n s.factorial (r+a+ψ)+auxiliaryRate s n (Cw+1)) ≤ A*Real.log n
  pair : (n:ℝ)^(s-1)*(rate s n s.factorial (r+a+ψ)+auxiliaryRate s n (Cw+1)) ≤ A*Real.log n/n
  pivot_id : (n:ℝ)^s*pivotRate s n lam d ξ = (bulkScale n:ℝ)^(1-ξ/2)/(2*lam*d)
  reserve_lower : ∀ β : ℝ, β*(n:ℝ)^s*pivotRate s n lam d ξ = β/(2*lam*d)*(bulkScale n:ℝ)^(1-ξ/2)
  reserve_upper : (n:ℝ)^s*pivotRate s n lam d ξ ≤ 2*bulkScale n
  side : (n:ℝ)^s*((d*lam:ℕ)*pivotRate s n lam d ξ) ≤ (bulkScale n:ℝ)^(1-ξ/2)/2

/-- The fractional weight ceiling determines the auxiliary probability, and
the main slack determines the tolerated strong-extension loss. -/
theorem choose_rates {s r d lam : ℕ} (sp : 0<s) (dp : 0<d) (lp : 0<lam)
    {a ψ Cw : ℝ} (ap : 0≤a) (ψp : 0<ψ) (wp : 0<Cw) :
    ∃ ε A : ℝ, 0 < ε ∧ 0 ≤ A ∧ ∀ ξ : ℝ, 0<ξ → ∀ᶠ n : ℕ in atTop, Rates s r n lam d a ψ ξ Cw ε A := by
  let R := (r:ℝ)+a+ψ
  let F := (s.factorial:ℝ)
  let C := Cw+1
  let ε := min (1/2:ℝ) (ψ/(4*R))
  let A := F*R+2*C
  have rp : 0 < R := by dsimp [R]; positivity
  have cp : 0 < C := by dsimp [C]; positivity
  have fp : 0 < F := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have ep : 0 < ε := lt_min (by norm_num) (by positivity)
  have es : ε ≤ 1/2 := min_le_left ..
  have pay := (le_div_iff₀ (by positivity : 0 < 4*R)).mp (min_le_right (1/2:ℝ) (ψ/(4*R)))
  change ε*(4*R) ≤ ψ at pay
  refine ⟨ε,A,ep,by dsimp [A]; positivity,?_⟩
  intro ξ ξp
  filter_upwards [log_rate_small A (show 0 < (1:ℝ) by norm_num),log_rate_small (2*C) ep,
    tendsto_bulkScale.eventually_ge_atTop 1,scale_bounds,eventually_ge_atTop (1:ℕ)] with n small tiny one bb n1
  let D := (bulkScale n:ℝ)
  let z := (n:ℝ)^s
  let x := Real.log n
  let M := rate s n s.factorial (r+a+ψ)
  let U := auxiliaryRate s n C
  let P := pivotRate s n lam d ξ
  have npos : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have xp : 0 ≤ x := Real.log_nonneg (by exact_mod_cast n1)
  have zp : 0 < z := pow_pos npos _
  have Dp : 0 < D := zero_lt_one.trans_le one
  have dpos : 0<(d:ℝ) := Nat.cast_pos.mpr dp
  have lpos : 0<(lam:ℝ) := Nat.cast_pos.mpr lp
  have m0 : 0≤M := div_nonneg (mul_nonneg (mul_nonneg fp.le rp.le) xp) zp.le
  have u0 : 0≤U := div_nonneg (mul_nonneg cp.le Dp.le) zp.le
  have uε : U ≤ ε := by
    change C*D/z ≤ ε
    apply le_trans _ (tiny s sp)
    apply div_le_div_of_nonneg_right _ zp.le
    linarith only [mul_le_mul_of_nonneg_left bb.2 cp.le]
  have tot : M+U ≤ A*x/z := by
    change F*R*x/z+C*D/z ≤ (F*R+2*C)*x/z
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ zp.le
    linarith only [mul_le_mul_of_nonneg_left bb.2 cp.le]
  have m1 : M ≤ 1 := (le_add_of_nonneg_right u0).trans (tot.trans (small s sp))
  have frac := Real.rpow_le_rpow_of_exponent_le one (show (3/4:ℝ) ≤ 1 by norm_num)
  have res := Real.rpow_le_rpow_of_exponent_le one (show 1-ξ/2 ≤ 1 by linarith only [ξp])
  rw [Real.rpow_one] at frac res
  have P0 : 0 ≤ P := div_nonneg (Real.rpow_nonneg Dp.le _) (by positivity)
  have pId : z*P = D^(1-ξ/2)/(2*lam*d) := by dsimp [P,pivotRate,z,D]; field_simp
  have sideId : z*((d*lam:ℕ)*P)=D^(1-ξ/2)/2 := by
    push_cast; dsimp [P,pivotRate,z,D]; field_simp
  have oneLD : 1 ≤ 2*(lam:ℝ)*d := by
    have l : 1≤(lam:ℝ) := by exact_mod_cast lp
    have dd : 1≤(d:ℝ) := by exact_mod_cast dp
    nlinarith only [one_le_mul_of_one_le_of_one_le l dd]
  refine ⟨⟨m0,m1⟩,⟨u0,by linarith only [uε,es]⟩,by dsimp [ordinaryScale]; linarith only [frac,Dp],
    P0,?_,?_,?_,?_,pId,?_,?_,sideId.le⟩
  · change ordinaryScale D*(Cw/z)+(d*lam:ℕ)*P ≤ (Cw+1)*D/z
    rw [le_div_iff₀ zp,add_mul,mul_assoc,div_mul_cancel₀ _ zp.ne',mul_comm _ z,sideId]
    dsimp [ordinaryScale]
    nlinarith only [res,mul_nonneg (Real.rpow_nonneg Dp.le (3/4:ℝ)) wp.le,Dp.le]
  · have e1 : 0 ≤ 1-ε := by linarith only [es]
    have rate : r+a+ψ/2 ≤ (1-ε)*R*(1-U) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left (sub_le_sub_left uε 1) (mul_nonneg e1 rp.le))
      dsimp only [R]
      nlinarith only [pay,mul_nonneg (sq_nonneg ε) rp.le]
    change _*x ≤ (1-ε)*z/F*(F*R*x/z*(1-U))
    calc _ ≤ ((1-ε)*R*(1-U))*x := mul_le_mul_of_nonneg_right rate xp
         _ = _ := by field_simp
  · change z*(M+U) ≤ A*x
    linarith only [(le_div_iff₀ zp).mp tot]
  · have id : (n:ℝ)^(s-1)*(n:ℝ) = z := by
      rw [← pow_succ]; congr 1; omega
    change (n:ℝ)^(s-1)*(M+U) ≤ A*x/n
    rw [le_div_iff₀ npos]
    nlinarith only [(le_div_iff₀ zp).mp tot,congrArg (fun y : ℝ => y*(M+U)) id]
  · intro β
    change β*z*P = _
    rw [mul_assoc,pId]; ring
  · change z*P ≤ 2*D
    rw [pId]
    linarith only [(div_le_self (Real.rpow_nonneg Dp.le (1-ξ/2)) oneLD).trans res,Dp]

end DesignThresholds.Bulk.Ordinary
