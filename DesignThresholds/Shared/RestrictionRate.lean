module

public import DesignThresholds.Shared.RestrictionLoss
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! Uniform asymptotic conversion of the finite restriction loss at confidence
exp(−N^(1/3)). The slot count m may be any number at most N. -/
noncomputable section
namespace DesignThresholds.Shared.Restriction.Input

open Filter Topology

/-- For h tending to infinity with log h at most B log N, the finite loss of the
restriction at z=N^(1/3) is uniformly o(N). The thresholds are explicit in their
quantifier order and independent of the actual slot count m and subsequent input. -/
theorem loss_uniform (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ h₀ ≥ (4:ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (m : ℕ) (h : ℝ), m ≤ N → h₀ ≤ h →
      Real.log h ≤ B * Real.log N →
      4*m/h + 8*Real.log h * ((m*(failureConstant/h^4) + (N:ℝ)^(1/3:ℝ))/Real.log 2 + 1) ≤ ε*N := by
  let a := 4 + 8*failureConstant/Real.log 2
  let c := (8/Real.log 2 + 8)*B
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0 ≤ failureConstant := by unfold failureConstant; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  let h₀ := max 4 (2*a/ε)
  have ht := (isLittleO_log_rpow_atTop (show (0:ℝ) < 2/3 by norm_num)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have small : Tendsto (fun N : ℕ => c * (Real.log N / (N:ℝ)^(2/3:ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using ht.const_mul c
  refine ⟨h₀, le_max_left _ _, eventually_atTop.mp ?_⟩
  filter_upwards [eventually_ge_atTop 1, small.eventually_lt_const (show 0 < ε/2 by positivity)]
    with N hN hsmall
  intro m h hm hh hlog
  have mN : (m:ℝ) ≤ N := by exact_mod_cast hm
  have N1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have N0 : (0:ℝ) < N := by linarith
  have h4 : 4 ≤ h := (le_max_left _ _).trans hh
  have h1 : 1 ≤ h := by linarith
  have hpos : 0 < h := by linarith
  have lh : 0 ≤ Real.log h := Real.log_nonneg h1
  let x := (N:ℝ)^(1/3:ℝ)
  let y := (N:ℝ)^(2/3:ℝ)
  have hx : 1 ≤ x := Real.one_le_rpow N1 (by norm_num)
  have hxy : x*y = N := by
    rw [show x*y = (N:ℝ)^(1/3:ℝ)*(N:ℝ)^(2/3:ℝ) by rfl, ← Real.rpow_add N0, show (1/3:ℝ)+2/3=1 by norm_num,
      Real.rpow_one]
  have hy : 0 < y := Real.rpow_pos_of_pos N0 _
  have first : a/h ≤ ε/2 := by
    rw [div_le_iff₀ hpos]
    have hm := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hh : 2*a/ε ≤ h)
    linarith only [hm]
  have log_over : Real.log h / h^4 ≤ 1/h := by
    rw [div_le_div_iff₀ (pow_pos hpos _) hpos]
    have hpow : h^2 ≤ h^4 := pow_le_pow_right₀ h1 (by decide)
    nlinarith only [mul_le_mul_of_nonneg_right (Real.log_le_self hpos.le) hpos.le, hpow]
  have main : 4*m/h + (8*failureConstant/Real.log 2) * (Real.log h/h^4) * m ≤ (ε/2)*N := by
    have hk : 0 ≤ 8*failureConstant/Real.log 2 := by positivity
    have estimate := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left log_over hk) (Nat.cast_nonneg m)
    have haN := mul_le_mul first mN (Nat.cast_nonneg _) (by positivity : 0 ≤ ε/2)
    dsimp [a] at haN
    linarith only [estimate, haN, show (4+8*failureConstant/Real.log 2)/h*m =
      4*m/h + (8*failureConstant/Real.log 2)*(1/h)*m by ring]
  have rest : 8*Real.log h*(x/Real.log 2+1) ≤ ε/2*N := by
    have times := mul_le_mul_of_nonneg_left hx (mul_nonneg (by norm_num : 0 ≤ (8:ℝ)) lh)
    have logs := mul_le_mul_of_nonneg_right hlog
      (show 0 ≤ (8/Real.log 2+8)*x by positivity)
    have r : c*Real.log N ≤ (ε/2)*y := by
      apply (div_le_iff₀ hy).mp
      rw [mul_div_assoc]
      exact hsmall.le
    have sc := mul_le_mul_of_nonneg_right r (show 0 ≤ x by positivity)
    dsimp [c] at sc
    linarith only [times, logs, sc, congrArg ((ε/2) * ·) hxy,
      show 8*Real.log h*(x/Real.log 2+1) = (8/Real.log 2)*Real.log h*x+8*Real.log h by ring]
  change 4*m/h + 8*Real.log h*((m*(failureConstant/h^4)+x)/Real.log 2+1) ≤ _
  linarith only [main, rest,
    show 8*Real.log h*((m*(failureConstant/h^4)+x)/Real.log 2+1) =
      (8*failureConstant/Real.log 2)*(Real.log h/h^4)*m + 8*Real.log h*(x/Real.log 2+1) by ring]

open Bernoulli

/-- With probability at least 1−exp(−N^(1/3)) a nonempty terminal family keeps
weight at least |F| exp(−εN). Thresholds are uniform over input families, fixed
degree scale and slot orders meeting the finite conditions. -/
theorem uniform_mass_all_types (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ h₀ ≥ (4:ℝ), ∃ N₀ : ℕ, ∀ {E I : Type*} [DecidableEq E] [DecidableEq I], ∀ N ≥ N₀, ∀ (F : Input E I) (b : Rates),
      F.slots.card ≤ N → h₀ ≤ b.h → Real.log b.h ≤ B * Real.log N → b.degree = b.Λ*b.h^8 →
      (∀ i, (F.pool i).card ≤ b.degree) → ∀ order : List I, order.Nodup → order.toFinset = F.slots →
      prob (F.original.biUnion id) b.p (fun H =>
        ¬ F.reachesMass b (F.original.card * Real.exp (-(ε*N))) H) ≤ Real.exp (-((N:ℝ)^(1/3:ℝ))) := by
  classical
  obtain ⟨h₀, hh₀, N₀, limit⟩ := loss_uniform B hε
  refine ⟨h₀, hh₀, N₀, ?_⟩
  intro E I _ _ N hN F b hm hh hlog hD degree order nd covers
  let z := (N:ℝ)^(1/3:ℝ)
  let loss := 4*F.slots.card/b.h + 8*Real.log b.h*((F.slots.card*(failureConstant/b.h^4)+z)/Real.log 2+1)
  have hbudget : loss ≤ ε*N := limit N hN F.slots.card b.h hm hh hlog
  have hprob := F.mass_confidence b (hh₀.trans hh) hD degree order nd covers z (by dsimp [z]; positivity)
  apply le_trans _ hprob
  rw [← expect_indicator, ← expect_indicator]
  apply expect_mono _ b.hp.le b.hp'
  intro H _
  by_cases good : F.reachesMass b (F.original.card * Real.exp (-loss)) H
  · obtain ⟨Q, W, hW, run, floor⟩ := good
    have good' : F.reachesMass b (F.original.card * Real.exp (-(ε*N))) H :=
      ⟨Q, W, hW, run, (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hbudget))
        (Nat.cast_nonneg _)).trans floor⟩
    simp [good']
    split_ifs <;> norm_num
  · change _ ≤ if ¬ F.reachesMass b (F.original.card * Real.exp (-loss)) H then 1 else 0
    simp [good]
    split_ifs <;> norm_num

/-- Specialization with fixed edge and slot types. -/
theorem uniform_mass {E I : Type*} [DecidableEq E] [DecidableEq I] (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ h₀ ≥ (4:ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (F : Input E I) (b : Rates),
      F.slots.card ≤ N → h₀ ≤ b.h → Real.log b.h ≤ B * Real.log N → b.degree = b.Λ*b.h^8 →
      (∀ i, (F.pool i).card ≤ b.degree) → ∀ order : List I, order.Nodup → order.toFinset = F.slots →
      prob (F.original.biUnion id) b.p (fun H =>
        ¬ F.reachesMass b (F.original.card * Real.exp (-(ε*N))) H) ≤ Real.exp (-((N:ℝ)^(1/3:ℝ))) := by
  obtain ⟨h₀, hh₀, N₀, tail⟩ := uniform_mass_all_types B hε
  exact ⟨h₀,hh₀,N₀,tail⟩

end DesignThresholds.Shared.Restriction.Input
