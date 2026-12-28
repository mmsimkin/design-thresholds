module

public import DesignThresholds.PhysicalArrival

@[expose] public section

/-! All four exceptional events have vanishing total mass at the stated
early and late levels, uniformly in the joint per-block outcomes. -/
noncomputable section
namespace DesignThresholds.Process
open Finset Bulk.Product Filter
open scoped Classical Topology
variable {V : Type} [DecidableEq V]

def arrivalFailure {Q : Finset (Finset V)} (F : Finset (Finset V)) (r n lam : ℕ)
    (b : ℝ) (core late : Finset Q) : Prop :=
  let low := lowFace r core ⌈b*Real.log n⌉₊
  (n:ℝ)^(1/4:ℝ)≤((F.filter low).card:ℝ) ∨ LowPath (blockFaces Q r) F late low ∨
    LowOverlap (blockFaces Q r) F late low ∨ lateDeficiency F r lam late

private theorem combine {E : Type} [Fintype E] [DecidableEq E] {Ω : E→Type} [∀i,Fintype (Ω i)]
    (L : Law Ω) (a b c d : (∀i,Ω i)→Prop) :
    prob L (fun x=>a x ∨ b x ∨ c x ∨ d x) ≤ prob L a+(prob L b+(prob L c+prob L d)) := by
  apply (prob_le_add L a _ _ (fun _ h=>h)).trans
  apply add_le_add_right
  apply (prob_le_add L b _ _ (fun _ h=>h)).trans
  exact add_le_add_right (prob_le_add L c d _ (fun _ h=>h)) _

theorem arrival_error {r s : ℕ} (hr : 1≤r) (hs : 1≤s) (d : ℕ) (c K : ℝ) (cp : 0<c) (kn : 0≤K)
    (err : ℝ) (hp : 0<err) :
    ∀ᶠ n : ℕ in atTop,∀ D : ℕ,c*D≤(n:ℝ)^s →
    ∀ {V : Type} [DecidableEq V] {Q F : Finset (Finset V)},(F.card:ℝ)≤K*(n:ℝ)^r →
    ∀ {Ω : Q→Type} [∀i,Fintype (Ω i)] (L : Law Ω) (core late : ∀i,Finset (Ω i)) (b : ℝ) (lam : ℕ),
    ArrivalEvents (F:=F) L core late r s d D n lam c b →
    prob L (fun x=>arrivalFailure F r n lam b (sampled core x) (sampled late x))≤err := by
  let x := (r:ℝ)+1/32
  let M := 1+(d:ℝ)*(1+x)
  let H := K*(1+M^2+d*c*x^2+1)
  have xp : 0≤x := by dsimp [x];positivity
  have mn : 0≤M := by dsimp [M];positivity
  have tend : Tendsto (fun n : ℕ => H*(n:ℝ)^(-(1/128):ℝ)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=H)).mul
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/128)).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have logbound := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/8)).bound (show (0:ℝ)<1 by norm_num)
  filter_upwards [tend.eventually_le_const hp,tendsto_natCast_atTop_atTop.eventually logbound,
    eventually_ge_atTop (1:ℕ)] with n final lg hn
  intro D upper V _ Q F count Ω _ L core late b lam events
  have n1 : 1≤(n:ℝ) := Nat.one_le_cast.mpr hn
  have np := zero_lt_one.trans_le n1
  have ln := Real.log_nonneg n1
  let a := (n:ℝ)^(1/8:ℝ)
  let u := (n:ℝ)^(-(r:ℝ)+1/8)
  let y := (n:ℝ)^(-(1/128):ℝ)
  have ap : 0≤a := Real.rpow_nonneg np.le _
  have al : 1≤a := Real.one_le_rpow n1 (by norm_num)
  have la : Real.log n≤a := by simpa only [Real.norm_eq_abs,abs_of_nonneg ln,show |(n:ℝ)^(1/8:ℝ)|=a from abs_of_nonneg ap,one_mul] using lg
  have small (z : ℝ) (hz : z≤ -(1/128)) : (n:ℝ)^z≤y := Real.rpow_le_rpow_of_exponent_le n1 hz
  have rn : 1≤(r:ℝ) := Nat.one_le_cast.mpr hr
  have up : 0≤u := Real.rpow_nonneg np.le _
  have one : (F.card:ℝ)*u/(n:ℝ)^(1/4:ℝ) ≤ K*y := by
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right count up) (Real.rpow_nonneg np.le _)).trans
    rw [mul_assoc,mul_div_assoc,←Real.rpow_natCast (n:=r),←Real.rpow_add np,←Real.rpow_sub np]
    exact mul_le_mul_of_nonneg_left (small _ (by linarith)) kn
  have pathscale : 1+(d:ℝ)*(1+x*Real.log n)≤M*a := by
    dsimp only [M];nlinarith only [al,mul_le_mul_of_nonneg_left al (Nat.cast_nonneg (α:=ℝ) d),
      mul_le_mul_of_nonneg_left la (mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) xp)]
  have path : F.card*(1+(d:ℝ)*(1+x*Real.log n))^2*u^2≤ K*M^2*y := by
    apply (mul_le_mul_of_nonneg_right (mul_le_mul count
      (pow_le_pow_left₀ (by positivity) pathscale 2) (sq_nonneg _) (by positivity)) (sq_nonneg _)).trans
    calc K*(n:ℝ)^r*(M*a)^2*u^2 = K*M^2*((n:ℝ)^r*(a*a)*(u*u)) := by ring
         _ ≤ _ := by
           dsimp only [a,u];rw [←Real.rpow_add np,←Real.rpow_add np,←Real.rpow_natCast (n:=r),
             ←Real.rpow_add np,←Real.rpow_add np]
           exact mul_le_mul_of_nonneg_left (small _ (by linarith)) (by positivity)
  have logpay := pow_le_pow_left₀ ln la 2
  have sn : (n:ℝ)^s=(n:ℝ)^(s-1)*n := by rw [←pow_succ,show s-1+1=s by omega]
  have probscale : D*(n:ℝ)^(s-1)*(rate s n c x)^2 ≤ c*x^2*(a*a)/(n:ℝ) := by
    rw [rate,div_pow,←mul_div_assoc,div_le_div_iff₀ (by positivity) np]
    have bnd := mul_le_mul_of_nonneg_right upper (show 0≤c*x^2*Real.log n^2*((n:ℝ)^(s-1)*n) by positivity)
    have paid := mul_le_mul_of_nonneg_left logpay (show 0≤c*x^2*((n:ℝ)^s)^2 by positivity)
    rw [←sn] at bnd
    calc _ = (c*D)*(c*x^2*Real.log n^2*((n:ℝ)^s)) := by rw [sn];ring
         _ ≤ _ := bnd.trans (by nlinarith only [paid])
  have overlap : F.card*(D*(d*((n^(s-1):ℕ)*((rate s n c x)^2*u)))) ≤ K*(d*c*x^2)*y := by
    push_cast
    calc _ = F.card*((D*(n:ℝ)^(s-1)*(rate s n c x)^2)*(d*u)) := by ring
         _ ≤ (K*(n:ℝ)^r)*((c*x^2*(a*a)/n)*(d*u)) := by gcongr
         _ = K*((d:ℝ)*c*x^2)*(((n:ℝ)^r*u)*(a*a)/(n:ℝ)) := by ring
         _ ≤ _ := by
           dsimp only [a,u];rw [←Real.rpow_natCast (n:=r),←Real.rpow_add np,←Real.rpow_add np,
             ←Real.rpow_add np]
           conv_lhs => arg 2;arg 2;rw [←Real.rpow_one (n:ℝ)]
           rw [←Real.rpow_sub np]
           exact mul_le_mul_of_nonneg_left (small _ (by linarith)) (by positivity)
  have high : F.card*(n:ℝ)^(-(r:ℝ)-1/128)≤K*y := by
    apply (mul_le_mul_of_nonneg_right count (Real.rpow_nonneg np.le _)).trans
    rw [mul_assoc,←Real.rpow_natCast (n:=r),←Real.rpow_add np]
    exact mul_le_mul_of_nonneg_left (small _ (by linarith)) kn
  apply le_trans (combine L _ _ _ _) (le_trans _ final)
  have a₁ := events.separation.many.trans one
  have a₂ := events.separation.path.trans path
  have a₃ := events.separation.overlap.trans overlap
  have a₄ := events.high.trans high
  change _ ≤ H*y
  dsimp only [H]
  linarith only [a₁,a₂,a₃,a₄]

end DesignThresholds.Process
