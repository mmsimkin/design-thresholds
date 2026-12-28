module

public import DesignThresholds.SharedLinkLists
public import DesignThresholds.PartiteCompression
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! Uniform scalar choices for the sparse filling induction. The pool and
logarithmic exponent are fixed before the tolerances. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Filter Finset PartiteBox
open scoped Classical Topology

theorem sharing_log {ι V F : Type*} [Fintype ι] [Fintype V] [Fintype F] (q n : ℕ)
    (two : 2 ≤ n) (parts : Fintype.card ι ≤ q) (room : Fintype.card V+Fintype.card F+1 ≤ n^2) :
    Real.log ((Fintype.card (Sharing.Test ι V F):ℝ)+1) ≤ (2*q+1 : ℕ)*Real.log n := by
  have count : Fintype.card (Sharing.Test ι V F)=(Fintype.card V+Fintype.card F+1)^Fintype.card ι := by
    simp [Sharing.Test]
  have bound : Fintype.card (Sharing.Test ι V F)+1 ≤ n^(2*q+1) := by
    rw [count,pow_succ]
    have upper : (Fintype.card V+Fintype.card F+1)^Fintype.card ι ≤ n^(2*q) := calc
      _ ≤ (n^2)^Fintype.card ι := Nat.pow_le_pow_left room _
      _ = n^(2*Fintype.card ι) := (pow_mul ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    have positive : 0<n^(2*q) := pow_pos (by omega) _
    nlinarith
  calc _ ≤ Real.log ((n:ℝ)^(2*q+1)) := Real.log_le_log (by positivity) (by exact_mod_cast bound)
       _ = _ := by rw [Real.log_pow]

theorem sparse_growth (d : ℕ) {c ξ : ℝ} (scale : 0<ξ) : ∀ᶠ n : ℕ in atTop,
    c*(Real.log n)^d ≤ ξ*n := by
  have lim := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 d one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have lim' : Tendsto (fun n : ℕ => c*((Real.log n)^d/(n:ℝ))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (lim.const_mul c)
  filter_upwards [lim'.eventually_le_const (show (0:ℝ)<ξ from scale),eventually_ge_atTop 1] with n good pos
  have nn : 0<(n:ℝ) := Nat.cast_pos.mpr pos
  rw [←mul_div_assoc,div_le_iff₀ nn] at good
  exact good

theorem graph_scale {δ : ℝ} (pos : 0<δ) (small : 10*δ≤1) : ∃ b : ℕ, 0<b ∧
    ∀ᶠ n : ℕ in atTop, ∃ k, let m := Fintype.card (Tower.graph k).Node; 2 ≤ m ∧ m ≤ n ∧ n ≤ b*m ∧ δ*n ≤ m ∧ (m:ℝ) ≤ 10*δ*n := by
  let b := ⌈δ⁻¹⌉₊
  have bp : 0<b := Nat.ceil_pos.mpr (inv_pos.mpr pos)
  refine ⟨b,bp,?_⟩
  have large := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop pos
  filter_upwards [large.eventually_ge_atTop 2] with n N
  change 2≤δ*(n:ℝ) at N
  let t := ⌈δ*n⌉₊
  have down : δ*n ≤ (t:ℝ) := Nat.le_ceil _
  have up : (t:ℝ) < δ*n+1 := Nat.ceil_lt_add_one (by linarith)
  have t2 : 2≤t := by exact_mod_cast (show (2:ℝ)≤t from N.trans down)
  obtain ⟨k,lower,upper⟩ := Tower.graph_orders t (by omega)
  let m := Fintype.card (Tower.graph k).Node
  have lo : δ*n ≤ (m:ℝ) := down.trans (Nat.cast_le.mpr lower)
  have hi : (m:ℝ) ≤ 10*δ*n := by
    have z : (m:ℝ) ≤ 5*(t:ℝ) := by exact_mod_cast upper
    linarith
  have bδ : 1 ≤ (b:ℝ)*δ := (div_le_iff₀ pos).mp (by simpa [one_div] using Nat.le_ceil δ⁻¹)
  refine ⟨k,t2.trans lower,?_,?_,lo,hi⟩
  · exact_mod_cast hi.trans (by nlinarith only [mul_le_mul_of_nonneg_right small (Nat.cast_nonneg n : (0:ℝ)≤n)] : 10*δ*n ≤ (n:ℝ))
  · exact_mod_cast (show (n:ℝ) ≤ (b:ℝ)*m by
      nlinarith only [mul_le_mul_of_nonneg_right bδ (Nat.cast_nonneg n : (0:ℝ)≤n),
        mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg b : (0:ℝ)≤b)])

end DesignThresholds.PartiteList
