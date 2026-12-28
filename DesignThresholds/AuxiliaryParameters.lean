module

public import DesignThresholds.DependentRates

@[expose] public section

/-! Choose a single auxiliary coefficient for all four independent sources,
and absorb the two polynomial failure terms. -/
noncomputable section
namespace DesignThresholds.Dependent
open Filter ArmLists

theorem auxiliary_parameters {s : ℕ} (sp : 0<s) (ids d M : ℕ) {role bulk pre : ℝ}
    (rn : 0≤role) (bn : 0≤bulk) (pn : 0≤pre) :
    ∃ C > (0:ℝ),∀ᶠ n : ℕ in atTop,
      let u := role/(n:ℝ)^s
      let v := ((n:ℝ)^s)⁻¹
      let l := auxiliaryRate s n pre
      let k := auxiliaryRate s n bulk
      let p := auxiliaryRate s n C
      (0≤u ∧ u≤1) ∧ (0≤v ∧ v≤1) ∧ (0≤l ∧ l≤1) ∧ (0≤k ∧ k≤1) ∧
        p≤1 ∧ l+ids*u+d*M*listCount n*v+k≤p := by
  obtain ⟨C,cp,cost⟩ := source_budget s ids d M rn bn pn
  obtain ⟨N,big⟩ := exists_nat_ge role
  refine ⟨C,cp,?_⟩
  filter_upwards [cost,scale_small (ε:=1) zero_lt_one,Bulk.log_rate_small C zero_lt_one,
    eventually_ge_atTop (max 1 N)] with n sum scale cap hn
  intro u v l k p
  have nr : (1:ℝ)≤n := Nat.one_le_cast.mpr (by omega)
  have dp : 0<(n:ℝ)^s := pow_pos (zero_lt_one.trans_le nr) _
  have un : 0≤u := div_nonneg rn dp.le
  have vn : 0≤v := inv_nonneg.mpr dp.le
  have ln : 0≤l := div_nonneg (mul_nonneg pn (Nat.cast_nonneg _)) dp.le
  have kn : 0≤k := div_nonneg (mul_nonneg bn (Nat.cast_nonneg _)) dp.le
  have s1 : (Bulk.bulkScale n:ℝ)≤Real.log n := by simpa only [one_mul] using scale.2
  have top : p≤1 := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left s1 cp.le) dp.le).trans (cap s sp)
  have ir := mul_nonneg (Nat.cast_nonneg ids (α:=ℝ)) un
  have arms : 0≤(d:ℝ)*M*listCount n*v := by positivity
  change l+ids*u+d*M*listCount n*v+k≤p at sum
  refine ⟨⟨un,(div_le_one dp).mpr (big.trans ((Nat.cast_le.mpr (show N≤n by omega)).trans (le_self_pow₀ nr sp.ne')))⟩,
    ⟨vn,inv_le_one_of_one_le₀ (one_le_pow₀ nr)⟩,⟨ln,?_⟩,⟨kn,?_⟩,top,sum⟩ <;> linarith only [sum,top,ir,arms,kn,ln]

theorem two_errors {n : ℕ} (hn : 2≤n) (a : ℝ) :
    (n:ℝ)^(-(a+1))+(n:ℝ)^(-(a+1))≤(n:ℝ)^(-a) := by
  have nr : (2:ℝ)≤n := by exact_mod_cast hn
  have np : (0:ℝ)<n := by linarith
  rw [show -(a+1)=-a+(-1) by ring,Real.rpow_add np,Real.rpow_neg_one]
  have h := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) nr)
    (Real.rpow_nonneg np.le (-a))
  simp only [one_div] at h
  linarith only [h]

end DesignThresholds.Dependent
