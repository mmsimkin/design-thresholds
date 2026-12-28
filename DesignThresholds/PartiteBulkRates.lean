module

public import DesignThresholds.BulkRates

@[expose] public section

/-! Rate comparisons for the partite bulk draw. A full transversal block has
one choice in each missing part. The vanishing fractional row discrepancy
costs less than the slack in the ordinary-copy degree window. -/
noncomputable section
open Filter
namespace DesignThresholds.Bulk.Partite
open Ordinary

theorem partite_rate_le (s n : ℕ) {R : ℝ} (hr : 0≤R) (one : 1≤n) :
    rate s n 1 R ≤ rate s n s.factorial R := by
  unfold rate
  apply div_le_div_of_nonneg_right _ (pow_nonneg (Nat.cast_nonneg n) _)
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast one))
  exact mul_le_mul_of_nonneg_right (Nat.one_le_cast.mpr (Nat.factorial_pos s)) hr

theorem partite_available (s n : ℕ) (r : ℕ) (ε a ψ C : ℝ) :
    (1-ε)*(n:ℝ)^s/s.factorial*(rate s n s.factorial (r+a+ψ)*(1-auxiliaryRate s n C)) =
    (1-ε)*(n:ℝ)^s*(rate s n 1 (r+a+ψ)*(1-auxiliaryRate s n C)) := by
  have f : (s.factorial:ℝ)≠0 := by positivity
  unfold rate
  field_simp

theorem row_error_small (M : ℝ) (nn : 0≤M) : ∀ᶠ n : ℕ in atTop,
    ordinaryScale (bulkScale n)*(M*Real.sqrt (Real.log n/n)) ≤ (bulkScale n:ℝ)^(3/4:ℝ)/8 := by
  have z := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have t : Tendsto (fun n : ℕ => 2*M*Real.sqrt (Real.log n^3/n)) atTop (nhds 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.continuousAt.tendsto.comp z).const_mul (2*M)
  filter_upwards [t.eventually_le_const (show (0:ℝ)<1/8 by norm_num),scale_bounds,
      tendsto_bulkScale.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with n small bound done hn
  have non : 0≤Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have eq : Real.log n*Real.sqrt (Real.log n/n)=Real.sqrt (Real.log n^3/n) := by
    rw [← Real.sqrt_sq non,← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    rw [Real.sqrt_sq non]
    ring
  have upper : ordinaryScale (bulkScale n)≤2*Real.log n :=
    (sub_le_self _ (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by norm_num))).trans bound.2
  calc _ ≤ 2*Real.log n*(M*Real.sqrt (Real.log n/n)) := mul_le_mul_of_nonneg_right upper (by positivity)
       _ = 2*M*Real.sqrt (Real.log n^3/n) := by rw [←eq];ring
       _ ≤ 1/8 := small
       _ ≤ _ := by gcongr;exact Real.one_le_rpow done (by norm_num)
end DesignThresholds.Bulk.Partite
