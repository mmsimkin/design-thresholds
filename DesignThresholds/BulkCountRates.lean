module

public import DesignThresholds.BulkCounts
public import DesignThresholds.BulkBallRate

@[expose] public section

/-! Uniform count bounds for the three scalar tests in the bulk matching. -/
noncomputable section
namespace DesignThresholds.Bulk.Product
variable {E : Type*} [Fintype E] [DecidableEq E] {Ω : E → Type*} [∀ i, Fintype (Ω i)] (L : Law Ω)

/-- Availability tilt chosen before all finite sampling models. -/
theorem available_tilt (R slack : ℝ) (hr : 0 ≤ R) (hs : 0 < slack) :
    ∃ θ t : ℝ, 0 < θ ∧ t ≤ 0 ∧ ∀ n : ℕ, 1 ≤ n → ∀ μ z : ℝ,
    (R+slack)*Real.log n ≤ μ → z ≤ θ*Real.log n →
    Real.exp ((Real.exp t-1)*μ-t*z) ≤ (n:ℝ)^(-(R+slack/2)) := by
  let v := slack/(4*(R+slack))
  let t := Real.log v
  let θ := slack/(4*(1+|t|))
  have vp : 0 < v := by dsimp [v]; positivity
  have vl : v < 1 := by dsimp [v]; rw [div_lt_one (by positivity)]; linarith
  have tn : t ≤ 0 := (Real.log_neg vp vl).le
  have θp : 0 < θ := by dsimp [θ]; positivity
  have paid : (-t)*θ ≤ slack/4 := by
    change (-t)*(slack/(4*(1+|t|))) ≤ slack/4
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),abs_of_nonpos tn]
    linarith only [hs]
  refine ⟨θ,t,θp,tn,?_⟩
  intro n hn μ z mean hz
  have p : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have xnon : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  rw [Real.rpow_def_of_pos p,Real.exp_le_exp]
  change (Real.exp (Real.log v)-1)*_ - _ ≤ _
  rw [Real.exp_log vp]
  have prod : v*(R+slack) = slack/4 := by dsimp [v]; field_simp
  have b := mul_le_mul_of_nonpos_left mean (show v-1 ≤ 0 by linarith only [vl])
  have a := mul_le_mul_of_nonneg_right paid xnon
  have c := congrArg (fun x : ℝ => x*Real.log n) prod
  linarith only [b,a,c,mul_le_mul_of_nonpos_left hz tn]

/-- A fixed θ>0 works for every face whose mean availability is at least
(R+slack)log n. The available-count failure exponent is R+slack/2. -/
theorem available_tail (R slack : ℝ) (hr : 0 ≤ R) (hs : 0 < slack) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ n : ℕ, 1 ≤ n → ∀ {I : Type*} (faces : Finset I)
      (hit : I → ∀ i, Finset (Ω i)),
      (∀ f ∈ faces, (R+slack)*Real.log n ≤ countMean L (hit f)) →
      prob L (fun x => ∃ f ∈ faces, ((sampled (hit f) x).card:ℝ) ≤ θ*Real.log n) ≤
        faces.card*(n:ℝ)^(-(R+slack/2)) := by
  obtain ⟨θ,t,hθ,ht,rate⟩ := available_tilt R slack hr hs
  refine ⟨θ,hθ,?_⟩
  intro n hn I faces hit hmean
  have bound := simultaneous_counts L faces hit (fun _ => t) (fun _ => θ*Real.log n)
    (fun f x => ((sampled (hit f) x).card:ℝ) ≤ θ*Real.log n)
    (fun _ _ _ h => mul_le_mul_of_nonpos_left h ht)
  apply bound.trans
  apply (Finset.sum_le_sum (g := fun _ => (n:ℝ)^(-(R+slack/2))) ?_).trans_eq
  · simp
  exact fun f hf => rate n hn _ _ (hmean f hf) le_rfl

/-- Codegree tilt chosen before all finite sampling models at order n. -/
theorem codegree_tilt (A R : ℝ) (hR : 0 ≤ R) (b : ℕ) (hr : R < b) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ t : ℝ, 0 ≤ t ∧ ∀ μ : ℝ, 0 ≤ μ → μ ≤ A*Real.log n/n →
    Real.exp ((Real.exp t-1)*μ-t*b) ≤ (n:ℝ)^(-R) := by
  let c := (1+R/b)/2
  have bp : 0 < (b:ℝ) := hR.trans_lt hr
  have cp : 0 < c := by dsimp [c]; positivity
  have small : c < 1 := by dsimp [c]; linarith only [(div_lt_one bp).mpr hr]
  have large : 0 < c*b-R := by dsimp [c]; field_simp; linarith
  have tend := (tendsto_rpow_atTop (sub_pos.mpr small)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [tend.eventually_ge_atTop (A/(c*b-R)),Filter.eventually_ge_atTop (1:ℕ)] with n enough hn
  have npos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have xnon := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
  let t := c*Real.log n
  have tp : 0 ≤ t := mul_nonneg cp.le xnon
  refine ⟨t,tp,?_⟩
  intro μ nz mean
  rw [Real.rpow_def_of_pos npos,Real.exp_le_exp]
  have em : Real.exp t = (n:ℝ)^c := by rw [Real.rpow_def_of_pos npos]; dsimp [t]; rw [mul_comm]
  have bound := mul_le_mul (show Real.exp t-1 ≤ (n:ℝ)^c by linarith only [em]) mean nz (Real.rpow_nonneg npos.le _)
  have en := (div_le_iff₀ large).mp enough
  change A ≤ (n:ℝ)^(1-c)*(c*b-R) at en
  have cancel : (n:ℝ)^c*(n:ℝ)^(1-c) = n := by rw [← Real.rpow_add npos,show c+(1-c)=1 by ring,Real.rpow_one]
  have paid : (n:ℝ)^c*(A*Real.log n/n) ≤ (c*b-R)*Real.log n := by
    rw [← mul_div_assoc,div_le_iff₀ npos]
    calc _ ≤ (n:ℝ)^c*(((n:ℝ)^(1-c)*(c*b-R))*Real.log n) := by gcongr
         _ = _ := by linarith only [congrArg (fun z : ℝ => z*((c*b-R)*Real.log n)) cancel]
  change _ - c*Real.log n*b ≤ _
  linarith only [bound,paid]


/-- At fixed integer threshold b, a codegree of mean A log n/n has upper
tail at most n^(-R) for any R<b. -/
theorem codegree_tail (A R : ℝ) (hR : 0 ≤ R) (b : ℕ) (hr : R < b) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ {I : Type*} (pairs : Finset I) (hit : I → ∀ i, Finset (Ω i)),
      (∀ j ∈ pairs, countMean L (hit j) ≤ A*Real.log n/n) →
      prob L (fun x => ∃ j ∈ pairs, b ≤ (sampled (hit j) x).card) ≤ pairs.card*(n:ℝ)^(-R) := by
  filter_upwards [codegree_tilt A R hR b hr] with n h
  obtain ⟨t,tp,rate⟩ := h
  intro I pairs hit hmean
  have bnd := simultaneous_counts L pairs hit (fun _ => t) (fun _ => (b:ℝ))
    (fun j x => b ≤ (sampled (hit j) x).card)
    (fun j _ x h => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) tp)
  apply bnd.trans
  apply (Finset.sum_le_sum (g := fun _ => (n:ℝ)^(-R)) ?_).trans_eq
  · simp
  exact fun j hj => rate _ (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun o _ => L.nonneg i o) (hmean j hj)

/-- Designated reserve tilt chosen before the physical copies and their law. -/
theorem reserve_cap_tilt {ξ : ℝ} (hξ : 0 < ξ) (R : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ t : ℝ, 0 ≤ t ∧ ∀ μ : ℝ, 0 ≤ μ → μ ≤ (bulkScale n:ℝ)^(1-ξ/2)/2 →
    Real.exp ((Real.exp t-1)*μ-t*bulkScale n) ≤ (n:ℝ)^(-R) := by
  let X (n : ℕ) := Real.log n
  have tx : Filter.Tendsto X Filter.atTop Filter.atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have tz := Real.tendsto_log_atTop.comp tx
  have tw := Real.tendsto_sqrt_atTop.comp tz
  filter_upwards [tz.eventually_ge_atTop 1,tw.eventually_ge_atTop (8*R/ξ),
    tz.eventually_ge_atTop (4/ξ),tx.eventually_ge_atTop 1,Filter.eventually_ge_atTop (1:ℕ)] with n logone big tall xone hn
  let x := X n
  let w := Real.sqrt (Real.log x)
  let D := (bulkScale n:ℝ)
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have xp : 0 < x := zero_lt_one.trans_le xone
  change 1 ≤ Real.log x at logone
  have wp : 0 < w := Real.sqrt_pos_of_pos (zero_lt_one.trans_le logone)
  have w2 : w^2 = Real.log x := Real.sq_sqrt (zero_le_one.trans logone)
  have xw : x ≤ D*w := (div_le_iff₀ wp).mp (Nat.le_ceil _)
  have sw : w ≤ Real.sqrt x := Real.sqrt_le_sqrt (Real.log_le_self xp.le)
  have sxp := Real.sqrt_pos_of_pos xp
  have sD : Real.sqrt x ≤ D := by
    apply (le_of_mul_le_mul_right · wp)
    calc Real.sqrt x*w ≤ Real.sqrt x*Real.sqrt x := by gcongr
         _ = x := Real.mul_self_sqrt xp.le
         _ ≤ D*w := xw
  have done : 1 ≤ D := (show 1 ≤ Real.sqrt x by simpa using Real.sqrt_le_sqrt xone).trans sD
  have dp := zero_lt_one.trans_le done
  have ld := Real.log_le_log sxp sD
  rw [Real.log_sqrt xp.le] at ld
  let t := ξ/2*Real.log D
  have tp : 0 ≤ t := mul_nonneg (by linarith only [hξ]) (Real.log_nonneg done)
  have en := (div_le_iff₀ hξ).mp big
  change 8*R ≤ w*ξ at en
  have en' := (div_le_iff₀ hξ).mp tall
  change 4 ≤ Real.log x*ξ at en'
  have pay : R*x ≤ (t-1/2)*D := by
    by_cases pos : 0 ≤ R
    · have q : R*w ≤ ξ/8*Real.log x := by nlinarith only [w2,mul_le_mul_of_nonneg_right en wp.le,congrArg (fun a : ℝ => ξ*a) w2]
      have z : R*w ≤ t-1/2 := by dsimp [t]; nlinarith only [q,en',mul_le_mul_of_nonneg_left ld hξ.le]
      nlinarith only [mul_le_mul_of_nonneg_right z dp.le,mul_le_mul_of_nonneg_left xw pos]
    · have z : 0 ≤ t-1/2 := by dsimp [t]; nlinarith only [en',mul_le_mul_of_nonneg_left ld hξ.le]
      exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge pos) xp.le).trans (mul_nonneg z dp.le)
  refine ⟨t,tp,?_⟩
  intro μ nz mean
  rw [Real.rpow_def_of_pos np,Real.exp_le_exp]
  have em : Real.exp t = D^(ξ/2) := by rw [Real.rpow_def_of_pos dp]; dsimp [t]; rw [mul_comm]
  have bound := mul_le_mul (show Real.exp t-1 ≤ D^(ξ/2) by linarith only [em]) mean nz (Real.rpow_nonneg dp.le _)
  change _ ≤ D^(ξ/2)*(D^(1-ξ/2)/2) at bound
  rw [← mul_div_assoc,← Real.rpow_add dp,show ξ/2+(1-ξ/2)=1 by ring,Real.rpow_one] at bound
  change _ - t*D ≤ x*(-R)
  linarith only [bound,pay]

/-- Reserve copies whose expected degree is at most D^(1-ξ/2)/2 exceed
D with superpolynomially small probability at the manuscript's bulk scale. -/
theorem reserve_cap_tail {ξ : ℝ} (hξ : 0 < ξ) (R : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ {I : Type*} (copies : Finset I) (hit : I → ∀ i, Finset (Ω i)),
      (∀ j ∈ copies, countMean L (hit j) ≤ (bulkScale n:ℝ)^(1-ξ/2)/2) →
      prob L (fun x => ∃ j ∈ copies, bulkScale n ≤ (sampled (hit j) x).card) ≤ copies.card*(n:ℝ)^(-R) := by
  filter_upwards [reserve_cap_tilt hξ R] with n h
  obtain ⟨t,tp,rate⟩ := h
  intro I copies hit hmean
  have bnd := simultaneous_counts L copies hit (fun _ => t) (fun _ => (bulkScale n:ℝ))
    (fun j x => bulkScale n ≤ (sampled (hit j) x).card)
    (fun j _ x h => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) tp)
  apply bnd.trans
  apply (Finset.sum_le_sum (g := fun _ => (n:ℝ)^(-R)) ?_).trans_eq
  · simp
  exact fun j hj => rate _ (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun o _ => L.nonneg i o) (hmean j hj)

end DesignThresholds.Bulk.Product
