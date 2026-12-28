module

public import DesignThresholds.FreeCoordinates
public import DesignThresholds.ArrivalRates
public import DesignThresholds.BulkScale

@[expose] public section

/-! Constants for verifying the exposure condition uniformly over all small
low-face sets and all admissible revelations in the actual process. -/
noncomputable section
namespace DesignThresholds.Process.Arrival
open Finset Filter
open scoped Classical Topology

theorem core_budget {r s : ℕ} (hr : 1≤r) (hs : 1≤s) (c err b : ℝ) (cp : 0<c)
    (bp : 0<b) (bs : b<((r:ℝ)-1/32)/4) :
    ∀ᶠ n : ℕ in atTop,∀ D L : ℕ, (n:ℝ)^s-err*(n:ℝ)^(s-1)≤c*D →
    (L:ℝ)≤(n:ℝ)^(1/4:ℝ) →
      let p := rate s n c ((r:ℝ)-1/32)
      let m := (n:ℝ)^s/(2*c)
      0≤p ∧ p≤1 ∧ m+L*(n^(s-1):ℕ)+(1/(4*c))*(n:ℝ)^s≤D ∧
      32≤p*m ∧ (⌈b*Real.log n⌉₊:ℝ)≤3*(p*m)/4 := by
  let x := (r:ℝ)-1/32
  have xp : 0<x := by have := Nat.cast_le (α:=ℝ).mpr hr;dsimp only [x];norm_num at this;linarith
  have tiny := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/4)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  obtain ⟨N,large⟩ := exists_nat_ge (8*err)
  have grow := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (max N 1),tiny.eventually_lt_const (show 0<1/(8*c) by positivity),
    grow.eventually_ge_atTop (64/x),Bulk.log_rate_small (c*x) zero_lt_one] with n hn small log cap
  intro D L full smallL p m
  have np : 0<(n:ℝ) := Nat.cast_pos.mpr (by omega)
  have ln := Real.log_nonneg (show 1≤(n:ℝ) by exact_mod_cast (by omega : 1≤n))
  have pc : p=c*x*Real.log n/(n:ℝ)^s := rfl
  have product : p*m=x*Real.log n/2 := by dsimp only [p,m,rate,x];field_simp
  have base : (n:ℝ)^(s-1)*n=(n:ℝ)^s := by rw [←pow_succ,show s-1+1=s by omega]
  have errSmall : 8*err≤(n:ℝ) := large.trans (Nat.cast_le.mpr (by omega))
  have small' : (n:ℝ)^(1/4:ℝ)≤n/(8*c) := by
    have t : (n:ℝ)^(-(3/4:ℝ))*n=(n:ℝ)^(1/4:ℝ) := by
      conv_lhs => rhs;rw [←Real.rpow_one (n:ℝ)]
      rw [←Real.rpow_add np];norm_num
    rw [←t];exact (mul_le_mul_of_nonneg_right small.le np.le).trans_eq (by ring)
  have lroom := (le_div_iff₀ (show 0<8*c by positivity)).mp (smallL.trans small')
  have bill := mul_le_mul_of_nonneg_right (show 8*(err+c*L)≤2*n by linarith only [errSmall,lroom]) (pow_nonneg np.le (s-1))
  have pm : 64≤x*Real.log n := by rw [mul_comm];exact (div_le_iff₀ xp).mp log
  refine ⟨by rw [pc];positivity,pc ▸ cap s (by omega),?_,by rw [product];linarith only [pm],?_⟩
  · dsimp only [m];push_cast
    apply le_of_mul_le_mul_left (a:=c) _ cp
    have simp₁ : c*((n:ℝ)^s/(2*c))=(n:ℝ)^s/2 := by field_simp
    have simp₂ : c*(1/(4*c)*(n:ℝ)^s)=(n:ℝ)^s/4 := by field_simp
    rw [mul_add,mul_add,simp₁,simp₂]
    nlinarith only [full,bill,base]
  · rw [product];have ceiling := (Nat.ceil_lt_add_one (mul_nonneg bp.le ln)).le
    have bsmall := mul_le_mul_of_nonneg_right bs.le ln
    change b*Real.log n≤x/4*Real.log n at bsmall
    linarith only [ceiling,bsmall,pm]

end DesignThresholds.Process.Arrival
