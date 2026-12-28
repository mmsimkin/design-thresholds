module

public import DesignThresholds.BulkBallRate

@[expose] public section

/-! Cutoffs at the paper's exact ceilings, chosen before the physical input. -/
noncomputable section
open Filter
namespace DesignThresholds.Bulk

theorem scale_bounds : ∀ᶠ n : ℕ in atTop,
    Real.sqrt (Real.log n) ≤ (bulkScale n:ℝ) ∧ (bulkScale n:ℝ) ≤ 2*Real.log n := by
  have tx := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [tx.eventually_ge_atTop 1,(Real.tendsto_log_atTop.comp tx).eventually_ge_atTop 1] with n xone lone
  let x := Real.log n
  change 1 ≤ x at xone
  change 1 ≤ Real.log x at lone
  have xp := zero_lt_one.trans_le xone
  have sone : 1 ≤ Real.sqrt (Real.log x) := by simpa using Real.sqrt_le_sqrt lone
  have sp := zero_lt_one.trans_le sone
  have sw := Real.sqrt_le_sqrt (Real.log_le_self xp.le)
  constructor
  · apply le_trans _ (Nat.le_ceil _)
    apply (le_div_iff₀ sp).mpr
    exact (mul_le_mul_of_nonneg_left sw (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt xp.le)
  · have h := (Nat.ceil_lt_add_one (div_nonneg xp.le sp.le)).le.trans
      (add_le_add_left (div_le_self xp.le sone) 1)
    change (⌈x/Real.sqrt (Real.log x)⌉₊:ℝ) ≤ 2*x
    linarith only [h,xone]

theorem tendsto_bulkScale : Tendsto (fun n : ℕ => (bulkScale n:ℝ)) atTop atTop :=
  tendsto_atTop_mono' _ (scale_bounds.mono (fun _ h => h.1)) (Real.tendsto_sqrt_atTop.comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))))

theorem log_rate_small (C : ℝ) {ε : ℝ} (hp : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, 0 < s → C*Real.log n/(n:ℝ)^s ≤ ε := by
  have z := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have lim : Tendsto (fun n : ℕ => max C 0*(Real.log n/(n:ℝ))) atTop (nhds 0) := by
    simpa [Function.comp_def] using z.const_mul (max C 0)
  filter_upwards [lim.eventually_le_const hp,Filter.eventually_ge_atTop (1:ℕ)] with n hn no
  intro s sz
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast no
  have pos := zero_lt_one.trans_le one
  calc _ ≤ (max C 0)*Real.log n/(n:ℝ)^s := by gcongr; exact le_max_left ..
       _ ≤ (max C 0)*Real.log n/n := by
         apply div_le_div_of_nonneg_left (mul_nonneg (le_max_right ..) (Real.log_nonneg one)) pos
         simpa only [pow_one] using (pow_le_pow_right₀ one (show 1 ≤ s by omega))
       _ ≤ ε := by simpa only [mul_div_assoc] using hn

/-- The deterministic repair budget, prescribed main degree threshold and
reserve-degree test all hold uniformly beyond a scalar cutoff. -/
theorem repair_scale (d b lam : ℕ) {θ ξ β : ℝ} (posθ : 0 < θ) (posξ : 0<ξ) (small : ξ≤1/4)
    (posβ : 0<β) : ∀ᶠ n : ℕ in atTop,
    let D := (bulkScale n:ℝ)
    let k := ballSize n
    1 ≤ D ∧ 96*d ≤ D^(3/4:ℝ) ∧ (b:ℝ) ≤ D^(3/4:ℝ) ∧
    ((k+k*lam*d)*b:ℕ) ≤ D^(3/4:ℝ)/4 ∧ ((k+k*lam*d)*b:ℕ) ≤ θ*Real.log n ∧
    D^(1-ξ)+D^(3/4:ℝ)/8 ≤ β*D^(1-ξ/2) := by
  let K := (1+(lam:ℝ)*d)*b
  have pos : 0 ≤ K := by dsimp [K]; positivity
  have grow (z : ℝ) (hz : 0 < z) := (tendsto_rpow_atTop hz).comp tendsto_bulkScale
  filter_upwards [tendsto_bulkScale.eventually_ge_atTop 1,scale_bounds,
    (grow (3/4) (by norm_num)).eventually_ge_atTop (max (96*(d:ℝ)) b),
    (grow (1/12) (by norm_num)).eventually_ge_atTop (8*K),
    (grow (1/3) (by norm_num)).eventually_ge_atTop (4*K/θ),
    (grow (ξ/2) (by positivity)).eventually_ge_atTop (2/β)] with n done bound big paid av rr
  let D := (bulkScale n:ℝ)
  let k := ballSize n
  have dp := zero_lt_one.trans_le done
  have e (a b c : ℝ) (h : a+b=c) : D^a*D^b = D^c := by rw [← Real.rpow_add dp,h]
  have e1 := e (2/3) (1/12) (3/4) (by norm_num)
  have e2 := e (2/3) (1/3) 1 (by norm_num)
  rw [Real.rpow_one] at e2
  have ks : (k:ℝ) ≤ 2*D^(2/3:ℝ) := by
    have q := Nat.ceil_lt_add_one (Real.rpow_nonneg dp.le (2/3:ℝ))
    have one := Real.one_le_rpow done (show 0≤(2/3:ℝ) by norm_num)
    change (⌈D^(2/3:ℝ)⌉₊:ℝ) ≤ _
    linarith
  have eval : (((k+k*lam*d)*b:ℕ):ℝ) = (k:ℝ)*K := by dsimp [K]; push_cast; ring
  have cap : (((k+k*lam*d)*b:ℕ):ℝ) ≤ D^(2/3:ℝ)*(2*K) := by
    rw [eval]; nlinarith only [mul_le_mul_of_nonneg_right ks pos]
  change 8*K ≤ D^(1/12:ℝ) at paid
  change 4*K/θ ≤ D^(1/3:ℝ) at av
  change 2/β ≤ D^(ξ/2) at rr
  change max (96*(d:ℝ)) b ≤ D^(3/4:ℝ) at big
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ 
  refine ⟨done,(le_max_left ..).trans big,(le_max_right ..).trans big,?_,?_,?_⟩
  · linarith only [cap,mul_le_mul_of_nonneg_left paid (Real.rpow_nonneg dp.le (2/3:ℝ)),e1]
  · have x := (div_le_iff₀ posθ).mp av
    have xx := mul_le_mul_of_nonneg_left x (Real.rpow_nonneg dp.le (2/3:ℝ))
    have paid2 : 4*K*D^(2/3:ℝ) ≤ θ*D := by
      nlinarith only [xx,congrArg (fun z : ℝ => z*θ) e2]
    linarith only [cap,paid2,mul_le_mul_of_nonneg_left bound.2 posθ.le]
  · have ex := e (1-ξ) (ξ/2) (1-ξ/2) (by ring)
    have power := Real.rpow_le_rpow_of_exponent_le done (show (3/4:ℝ) ≤ 1-ξ by linarith)
    have x := mul_le_mul_of_nonneg_left ((div_le_iff₀ posβ).mp rr) (Real.rpow_nonneg dp.le (1-ξ))
    nlinarith only [power,x,congrArg (fun z : ℝ => z*β) ex,Real.rpow_nonneg dp.le (1-ξ)]

end DesignThresholds.Bulk
