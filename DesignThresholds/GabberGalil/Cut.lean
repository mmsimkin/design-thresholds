module

public import DesignThresholds.GabberGalil.Energy
public import DesignThresholds.TowerDegrees
public import DesignThresholds.CutVariation

@[expose] public section

/-! Edge expansion for the single-level unit-shear graph on the two-dimensional torus.
Each forward move has its own edge index, including when endpoints coincide. -/

namespace DesignThresholds.PartiteBox
open Finset Cslib.RotationMap

/-- Every set containing at most half the torus vertices has at least a sixth as
many indexed crossing edges. This is uniform in the nonzero modulus. -/
theorem gabberGalil_cut (n : ℕ) [NeZero n] (S : Finset (ZMod n × ZMod n))
    (half : 2 * S.card ≤ Fintype.card (ZMod n × ZMod n)) :
    (1 / 6 : ℝ) * S.card ≤
      ((cut (Tower.moveEnds (gabberGalilMove n)) S).card : ℝ) := by
  classical
  let m : ℝ := Fintype.card (ZMod n × ZMod n)
  have mp : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  let a : ℝ := S.card / m
  have am : a * m = S.card := div_mul_cancel₀ _ mp.ne'
  have aHalf : 2*a ≤ 1 := by
    apply le_of_mul_le_mul_right _ mp
    rw [mul_assoc, am, one_mul]
    dsimp only [m]
    exact_mod_cast half
  let indicator (v : ZMod n × ZMod n) : ℝ := if v ∈ S then 1 else 0
  have total : ∑ v, indicator v = (S.card : ℝ) := by
    simp [indicator]
  let f (v : ZMod n × ZMod n) := indicator v - a
  have centered : ∑ v, f v = 0 := by
    simp only [f, sum_sub_distrib, total, sum_const, card_univ, nsmul_eq_mul]
    change (S.card : ℝ) - m * a = 0
    linarith
  have row (v : ZMod n × ZMod n) : f v ^ 2 = indicator v * (1 - 2*a) + a^2 := by
    by_cases h : v∈S <;> simp [f, indicator, h]
    all_goals ring
  have size : (S.card : ℝ) / 2 ≤ ∑ v, f v ^ 2 := by
    simp_rw [row]
    rw [sum_add_distrib, ← sum_mul, total, sum_const, card_univ, nsmul_eq_mul]
    change (S.card : ℝ)/2 ≤ S.card*(1-2*a) + m*a^2
    nlinarith only [am, mul_le_mul_of_nonneg_left aHalf (Nat.cast_nonneg S.card),
      congrArg (fun u => a * u) am]
  let ends := Tower.moveEnds (gabberGalilMove n)
  have term (v : ZMod n × ZMod n) (i : Fin 4) : (f (gabberGalilMove n i v) - f v)^2 =
      if cross S (ends (v,i)) then (1:ℝ) else 0 := by
    by_cases hv : v∈S <;> by_cases hw : gabberGalilMove n i v∈S <;>
      simp [cross, ends, Tower.moveEnds, hv, hw, f, indicator]
    all_goals ring_nf
    all_goals simp
  have edges : ∑ k, ∑ v, (f (gabberGalilMove n k v) - f v)^2 =
      ((cut ends S).card : ℝ) := by
    rw [sum_comm]
    simp_rw [term]
    rw [← Fintype.sum_prod_type (f := fun e : (ZMod n × ZMod n) × Fin 4 => if cross S (ends e) then (1:ℝ) else 0)]
    simp [cut]
  have paid := sum_sq_le_gabberGalil f centered
  rw [edges] at paid
  change (1/6:ℝ)*S.card ≤ ((cut ends S).card : ℝ)
  linarith

end DesignThresholds.PartiteBox
