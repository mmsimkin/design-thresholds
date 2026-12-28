module

public import DesignThresholds.InstallBundles
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! Numerical form of the §8 failed-installation budget. -/
noncomputable section
open Filter Topology
namespace DesignThresholds.ArmLists

/-- Lists provided through every potential root face in each bundle. -/
def listCount (n : ℕ) := ⌈Real.sqrt (Real.log n)⌉₊

theorem listCount_tendsto : Tendsto (fun n : ℕ => (listCount n:ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_ceil _) (Real.tendsto_sqrt_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

/-- For the full real error budget k exp(−c L_n)+n^(3r/4), normalized by n^r,
the error vanishes uniformly over every allowed number k of attempts. -/
theorem failure_budget_small {c : ℝ} (hc : 0 < c) (C : ℝ) {r : ℕ} (hr : 0 < r) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (k:ℝ) ≤ C*(n:ℝ)^r →
      k*Real.exp (-c*listCount n)+(n:ℝ)^((3/4:ℝ)*r) ≤ ε*(n:ℝ)^r := by
  have t := (Real.tendsto_exp_atBot.comp (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) listCount_tendsto)).const_mul C
  have a : 0 < (r:ℝ)/4 := by positivity
  have e := (tendsto_rpow_neg_atTop a).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have lim : Tendsto (fun n : ℕ => C*Real.exp (-c*listCount n)+(n:ℝ)^(-(r:ℝ)/4)) atTop (𝓝 0) := by
    simpa [Function.comp_def,neg_div] using t.add e
  filter_upwards [lim.eventually_le_const he,Filter.eventually_ge_atTop (1:ℕ)] with n small hn
  intro k cap
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have eq : (n:ℝ)^((3/4:ℝ)*r) = (n:ℝ)^(-(r:ℝ)/4)*(n:ℝ)^r := by
    rw [← Real.rpow_natCast,← Real.rpow_add np]; congr 1; ring
  rw [eq]
  have bound := mul_le_mul_of_nonneg_right small (pow_pos np r).le
  linarith only [bound,mul_le_mul_of_nonneg_right cap (Real.exp_pos (-c*listCount n)).le]

namespace Installation
variable {I B X S : Type*} [DecidableEq I] [DecidableEq B] (D : Installation I B X S)

/-- The manuscript's explicit finite bound, exp(−n^(r/2)/(4C)). Its event
includes every prefix through the final stopped state. -/
theorem prefix_bound {n r M : ℕ} {C c p : ℝ} {good : S → (I → ℕ) → Prop}
    (hn : 0 < n) (hC : 1 ≤ C) (hp : 0 ≤ p) (hp' : p ≤ 1) (hc : 0 ≤ c)
    (data : D.Supply M (listCount n) p c good) {s : S} (initial : good s (fun _ => 0))
    (cap : (M*D.faces.card:ℕ) ≤ C*(n:ℝ)^r) :
    let k := M*D.faces.card
    Bernoulli.prob (D.unread M (listCount n) (fun _ => 0)) p (fun H => ∃ l ≤ k,
      k*Real.exp (-c*listCount n)+(n:ℝ)^((3/4:ℝ)*r) ≤
        (D.exposure M (listCount n)).count l (s,fun _ => 0) H) ≤
      Real.exp (-(n:ℝ)^((r:ℝ)/2)/(4*C)) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have one : (1:ℝ) ≤ n := by exact_mod_cast hn
  have cp := zero_lt_one.trans_le hC
  have zp := Real.rpow_pos_of_pos np ((3/4:ℝ)*r)
  have order : (n:ℝ)^((3/4:ℝ)*r) ≤ (n:ℝ)^r := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le one (by linarith only [show 0 ≤ (r:ℝ) from Nat.cast_nonneg r])
  have room : (n:ℝ)^((3/4:ℝ)*r) ≤ 2*(C*(n:ℝ)^r) := by
    linarith only [order,mul_le_mul_of_nonneg_right hC (pow_pos np r).le,pow_pos np r]
  apply (D.failure_budget hp hp' hc data initial (M*D.faces.card) (mul_pos cp (pow_pos np r)) cap zp.le room).trans_eq
  congr 1
  have power : ((n:ℝ)^((3/4:ℝ)*r))^2 = (n:ℝ)^((r:ℝ)/2)*(n:ℝ)^r := by
    rw [← Real.rpow_natCast (n := 2),← Real.rpow_mul np.le,← Real.rpow_natCast (n := r),
      ← Real.rpow_add np]
    congr 1; push_cast; ring
  rw [power]; field_simp

end Installation
end DesignThresholds.ArmLists
