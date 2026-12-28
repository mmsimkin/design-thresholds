module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Tactic

@[expose] public section

/-! The finite product-box duality used for the real solution in Appendix A. -/
noncomputable section
namespace DesignThresholds.PartiteBox
open Finset Matrix
open scoped Classical
variable {I J : Type*} [Fintype I] [Fintype J]

/-- The support function of the image of the coordinate box of radius C
is C times the sum of the absolute values of the dual coordinates. -/
theorem real_box (U : Matrix I J ℝ) (x : I→ℝ) {C : ℝ} (cp : 0≤C) :
    (∃ y : J→ℝ,U.mulVec y=x ∧ ∀ j,|y j|≤C) ↔
      ∀ f : I→ℝ, |f ⬝ᵥ x|≤C*∑ j,|vecMul f U j| := by
  constructor
  · rintro ⟨y,rfl,bound⟩ f
    rw [dotProduct_mulVec,mul_sum]
    apply (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
    intro j _
    rw [abs_mul,mul_comm C]
    exact mul_le_mul_of_nonneg_left (bound j) (abs_nonneg _)
  intro dual
  let box : Set (J→ℝ) := Set.Icc (fun _ => -C) (fun _ => C)
  let image := U.mulVecLin '' box
  suffices hx : x∈image by
    obtain ⟨y,hy,eq⟩ := hx
    exact ⟨y,eq,fun j => abs_le.mpr ⟨hy.1 j,hy.2 j⟩⟩
  by_contra out
  have cv : Convex ℝ image := (convex_Icc ..).linear_image U.mulVecLin
  have compact : IsCompact image := isCompact_Icc.image U.mulVecLin.continuous_of_finiteDimensional
  obtain ⟨L,t,sep,far⟩ := geometric_hahn_banach_closed_point cv compact.isClosed out
  let f (i : I) := L (Pi.single i 1)
  have represent (u : I→ℝ) : L u=f ⬝ᵥ u := by
    have expand : u=∑ i,u i • (Pi.single i 1 : I→ℝ) := by
      ext j
      simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite]
    calc L u = L (∑ i,u i • (Pi.single i 1 : I→ℝ)) := congrArg L expand
         _ = f ⬝ᵥ u := by simp only [map_sum,map_smul,smul_eq_mul,dotProduct,f,mul_comm]
  let a := vecMul f U
  let y (j : J) := if 0≤a j then C else -C
  have inside : y∈box := by
    constructor <;> intro j <;> dsimp [y] <;> split <;> linarith
  have maxValue : L (U.mulVec y)=C*∑ j,|a j| := by
    rw [represent,dotProduct_mulVec,mul_sum]
    apply sum_congr rfl
    intro j _
    change a j*y j=_
    by_cases sign : 0≤a j
    · simp [y,sign,abs_of_nonneg sign,mul_comm]
    · simp [y,sign,abs_of_neg (lt_of_not_ge sign),mul_comm]
  have small := sep (U.mulVec y) ⟨y,inside,rfl⟩
  rw [maxValue] at small
  rw [represent] at far
  exact (not_lt_of_ge ((le_abs_self _).trans (dual f))) (small.trans far)

end DesignThresholds.PartiteBox
