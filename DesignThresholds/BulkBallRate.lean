module

public import DesignThresholds.BulkBalls

@[expose] public section

/-! The manuscript's integer choices of D and k give an exceptional-ball bound
smaller than any prescribed inverse power, uniformly over the finite input. -/
noncomputable section
namespace DesignThresholds.Bulk
open Filter

def bulkScale (n : ℕ) : ℕ := ⌈Real.log n / Real.sqrt (Real.log (Real.log n))⌉₊

def ballSize (n : ℕ) : ℕ := ⌈((bulkScale n:ℝ)^(2/3:ℝ))⌉₊

/-- Taking any exponent larger than the failure exponent gives the little-o
claim, with all constant parameters chosen before n. -/
theorem exceptional_ball_rate {d lam : ℕ} (hd : 0 < d) (hl : 0 < lam) {A : ℝ} (ha : 0 ≤ A)
    (r a : ℝ) : ∀ᶠ n : ℕ in atTop,
    let k := ballSize n
    let u := (bulkScale n:ℝ)^(1/4:ℝ)
    (n:ℝ)^r*((1+d*((2*k:ℕ)+A*Real.log n))^(2*k)*
      (((3*lam:ℕ):ℝ)^k*Real.exp (-(k:ℝ)*u^2/(65536*d)))) ≤ (n:ℝ)^(-a) := by
  let X (n : ℕ) := Real.log n
  let Y (n : ℕ) := (X n)^(1/24:ℝ)
  let C := 1+(d:ℝ)*(6+A)
  let T := ((3*lam:ℕ):ℝ)
  let H := 65536*(d:ℝ)
  have hp : 0 < H := by dsimp [H]; positivity
  have cp : 0 < C := by dsimp [C]; positivity
  have tp : 0 < T := by dsimp [T]; positivity
  have tx : Tendsto X atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ty : Tendsto Y atTop atTop := (tendsto_rpow_atTop (by norm_num : 0 < (1/24:ℝ))).comp tx
  have smallLog := tx.eventually ((isLittleO_log_rpow_atTop (by norm_num : 0 < (1/24:ℝ))).bound (show 0 < (1:ℝ) by norm_num))
  filter_upwards [Real.tendsto_log_atTop.comp tx |>.eventually_ge_atTop 1,
    tx.eventually_ge_atTop 1,ty.eventually_ge_atTop 1,ty.eventually_ge_atTop (Real.log C),
    ty.eventually_ge_atTop (Real.log T),ty.eventually_ge_atTop (10*H),
    ty.eventually_ge_atTop (2*H*(r+a)),smallLog,Filter.eventually_ge_atTop (1:ℕ)] with
    n logone xone yone yc yt yh yr logsmall hn
  let x := X n
  let y := Y n
  let D := (bulkScale n:ℝ)
  let k := ballSize n
  let u := D^(1/4:ℝ)
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have xp : 0 < x := zero_lt_one.trans_le xone
  have yp : 0 < y := zero_lt_one.trans_le yone
  change 1 ≤ Real.log x at logone
  have log_y : Real.log x ≤ y := by
    simpa [Real.norm_eq_abs,abs_of_nonneg ((zero_le_one: (0:ℝ) ≤ 1).trans logone),
      abs_of_nonneg (Real.rpow_nonneg xp.le _),x,Y,y] using logsmall
  have yeq : y^24 = x := by
    dsimp [y,Y,x]
    rw [← Real.rpow_mul_natCast xp.le]; norm_num; rfl
  have sone : 1 ≤ Real.sqrt (Real.log x) := by simpa using Real.sqrt_le_sqrt logone
  have sy : Real.sqrt (Real.log x) ≤ y := Real.sqrt_le_iff.mpr ⟨yp.le,by nlinarith only [log_y,mul_le_mul_of_nonneg_left yone yp.le]⟩
  have sp := zero_lt_one.trans_le sone
  have lower : y^23 ≤ D := by
    apply le_trans _ (Nat.le_ceil _)
    apply (le_div_iff₀ sp).mpr
    calc y^23*Real.sqrt (Real.log x) ≤ y^23*y := by gcongr
         _ = x := by rw [← yeq]; ring
  have done : 1 ≤ D := (one_le_pow₀ (n := 23) yone).trans lower
  have dp := zero_lt_one.trans_le done
  have upper : D ≤ x+1 := by
    apply (Nat.ceil_lt_add_one (div_nonneg xp.le sp.le)).le.trans
    linarith only [div_le_self xp.le sone]
  have klo : D^(2/3:ℝ) ≤ (k:ℝ) := Nat.le_ceil _
  have khi : (k:ℝ) ≤ x+2 := by
    apply (Nat.ceil_lt_add_one (Real.rpow_nonneg dp.le (2/3:ℝ))).le.trans
    have le := Real.rpow_le_rpow_of_exponent_le done (by norm_num : (2/3:ℝ) ≤ 1)
    rw [Real.rpow_one] at le
    linarith only [le,upper]
  have usq : u^2 = D^(1/2:ℝ) := by
    dsimp [u]; rw [← Real.rpow_mul_natCast dp.le]; norm_num
  have mono (p : ℝ) (pp : 0 ≤ p) (i : ℕ) (ip : (i:ℝ) ≤ 23*p) : y^i ≤ D^p := by
    apply le_trans _ (Real.rpow_le_rpow (pow_nonneg yp.le 23) lower pp)
    rw [← Real.rpow_natCast_mul yp.le,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le yone ip
  have uy : y^2 ≤ u^2 := usq ▸ mono _ (by norm_num) _ (by norm_num)
  have κ : x*y ≤ (k:ℝ)*u^2 := by
    rw [usq,← yeq]
    calc y^24*y = y^25 := by ring
         _ ≤ D^((2/3:ℝ)+1/2) := mono _ (by norm_num) _ (by norm_num)
         _ = D^(2/3:ℝ)*D^(1/2:ℝ) := Real.rpow_add dp .. 
         _ ≤ _ := by gcongr
  let G := 1+(d:ℝ)*((2*k:ℕ)+A*x)
  have gp : 0 < G := by dsimp [G]; positivity
  have gcap : G ≤ C*x := by
    dsimp [G,C]; push_cast
    have z := mul_le_mul_of_nonneg_left (show 2*(k:ℝ)+A*x ≤ (6+A)*x by linarith only [khi,xone]) (Nat.cast_nonneg d)
    linarith only [z,xone]
  have logG := Real.log_le_log gp gcap
  rw [Real.log_mul cp.ne' xp.ne'] at logG
  change Real.log C ≤ y at yc
  change Real.log T ≤ y at yt
  change 10*H ≤ y at yh
  change 2*H*(r+a) ≤ y at yr
  have step : 2*Real.log G + Real.log T ≤ u^2/(2*H) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have t := mul_le_mul_of_nonneg_right (show 2*Real.log G+Real.log T ≤ 5*y by linarith only [logG,log_y,yc,yt])
      (show 0 ≤ 2*H by positivity)
    nlinarith only [t,uy,mul_le_mul_of_nonneg_right yh yp.le]
  have roots : (r+a)*x ≤ (k:ℝ)*u^2/(2*H) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [κ,mul_le_mul_of_nonneg_left yr xp.le]
  change (n:ℝ)^r*(G^(2*k)*(T^k*Real.exp (-(k:ℝ)*u^2/H))) ≤ (n:ℝ)^(-a)
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_exp,
    Real.log_rpow np,Real.log_rpow np]
  change r*x+((2*k:ℕ)*Real.log G+((k:ℝ)*Real.log T+ -(k:ℝ)*u^2/H)) ≤ -a*x
  push_cast
  have each := mul_le_mul_of_nonneg_left step (Nat.cast_nonneg k)
  field_simp [hp.ne'] at each roots ⊢
  linarith only [each,roots]

end DesignThresholds.Bulk
