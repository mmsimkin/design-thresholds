module

public import DesignThresholds.TensorBox

@[expose] public section

/-! A coordinatewise comparison of finite tensor transforms in counting ℓ₁. -/

noncomputable section
namespace DesignThresholds.PartiteBox.Tensor
open Finset
open scoped Classical
variable {ι V W : Type*} [Fintype ι] [Fintype V] [Fintype W]

/-- Apply the dual of the tensor product of the displayed one-coordinate matrices. -/
def transform (A : ι → V → W → ℝ) (f : (ι → V) → ℝ) (y : ι → W) : ℝ :=
  ∑ x, f x * ∏ j, A j (x j) (y j)

private theorem replace_axis (A B : ι → V → W → ℝ) (i : ι)
    (off : ∀ j, j ≠ i → A j = B j) (f : (ι → V) → ℝ) {C : ℝ}
    (axis : ∀ g : V → ℝ, ∑ w, |∑ v, g v * A i v w| ≤ C * ∑ w, |∑ v, g v * B i v w|) :
    ∑ y, |transform A f y| ≤ C * ∑ y, |transform B f y| := by
  let split := Equiv.funSplitAt i W
  let residual (rest : {j : ι // j ≠ i} → W) (v : V) :=
    ∑ x ∈ univ.filter (fun x : ι → V => x i = v), f x *
      ∏ j : {j : ι // j ≠ i}, A j (x j) (rest j)
  have separate (D : ι → V → W → ℝ) (same : ∀ j, j ≠ i → A j = D j) (y : ι → W) :
      transform D f y = ∑ v, residual (split y).2 v * D i v (y i) := by
    unfold transform
    rw [← sum_fiberwise univ (fun x : ι → V => x i)]
    apply sum_congr rfl
    intro v _
    dsimp only [residual]
    rw [sum_mul]
    apply sum_congr rfl
    intro x hx
    have hi := (mem_filter.mp hx).2
    have others : ∏ j : {j : ι // j ≠ i}, A j (x j) ((split y).2 j) =
        ∏ j ∈ univ.erase i, D j (x j) (y j) := by
      rw [prod_subtype (p := fun j => j ≠ i) (univ.erase i) (fun j => by simp) (fun j => D j (x j) (y j))]
      apply prod_congr rfl
      intro j _
      rw [same j j.property]
      rfl
    rw [others, ← mul_prod_erase univ (fun j => D j (x j) (y j)) (mem_univ i), hi]
    ring
  have sumForm (D : ι → V → W → ℝ) (same : ∀ j, j ≠ i → A j = D j) :
      ∑ y, |transform D f y| = ∑ rest, ∑ w, |∑ v, residual rest v * D i v w| := by
    rw [← Fintype.sum_prod_type_right (f := fun p : W × ({j : ι // j ≠ i} → W) =>
      |∑ v, residual p.2 v * D i v p.1|)]
    exact Fintype.sum_equiv split _ _ fun y => congrArg abs (separate D same y)
  rw [sumForm A (fun _ _ => rfl), sumForm B off, mul_sum]
  exact sum_le_sum fun rest _ => axis (residual rest)

/-- Tensoring any number of one-coordinate dual ℓ₁ comparisons costs the product
of their constants. The output alphabet permits zero padding. -/
theorem compare (A B : ι → V → W → ℝ) (f : (ι → V) → ℝ) {C : ℝ} (cp : 0 ≤ C)
    (axis : ∀ i (g : V → ℝ), ∑ w, |∑ v, g v * A i v w| ≤ C * ∑ w, |∑ v, g v * B i v w|) :
    ∑ y, |transform A f y| ≤ C ^ Fintype.card ι * ∑ y, |transform B f y| := by
  let mix (S : Finset ι) (j : ι) := if j ∈ S then A j else B j
  have bound (S : Finset ι) :
      ∑ y, |transform (mix S) f y| ≤ C^S.card * ∑ y, |transform B f y| := by
    induction S using Finset.induction_on with
    | empty => simp [mix]
    | @insert i S hi ih =>
      have front := replace_axis (mix (insert i S)) (mix S) i (fun j ne => by simp [mix, ne]) f
        (C := C) (fun g => by simpa [mix,hi] using axis i g)
      exact front.trans ((mul_le_mul_of_nonneg_left ih cp).trans_eq (by
        rw [card_insert_of_notMem hi, pow_succ']; ring))
  simpa [mix] using bound univ

end DesignThresholds.PartiteBox.Tensor
