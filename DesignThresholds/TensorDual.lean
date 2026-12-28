module

public import DesignThresholds.TensorAxes

@[expose] public section

/-! Real bounded solutions for the concatenated signed boxes of Appendix A.2. -/

noncomputable section
namespace DesignThresholds.PartiteBox.Tensor
open Finset Matrix
open scoped Classical
variable {ι V E : Type*} [Fintype ι] [Fintype V] [Nonempty V] [Fintype E]

/-- Dual bound for an arbitrary collection of earlier intersections. Its constant
depends only on their common coordinate count and the edge expansion constant. -/
theorem dual (ends : E → V × V) {a : ℝ} (ap : 0 < a)
    (expands : ∀ T : Finset V, 2*T.card ≤ Fintype.card V → a*T.card ≤ ((cut ends T).card : ℝ))
    (earlier : Finset (Finset ι)) (x : (ι → V) → ℝ) (zero : ZeroProjections earlier x)
    {H : ℝ} (hp : 0 ≤ H) (bound : ∀ v, |x v| ≤ H) (f : (ι → V) → ℝ) :
    |f ⬝ᵥ x| ≤ (H * max 1 (2/a)^Fintype.card ι) *
      ∑ c, |vecMul f (realMatrix (matrix ends earlier)) c| := by
  let good := univ.filter (Admissible earlier)
  let pair (S : Finset ι) := ∑ v, x v * transform (mode S) f v
  have split : f ⬝ᵥ x = ∑ S ∈ good, pair S := by
    have whole : (∑ S, pair S) = f ⬝ᵥ x := by
      dsimp only [pair]
      rw [sum_comm]
      simp_rw [← mul_sum,sum_modes]
      exact sum_congr rfl fun v _ => mul_comm .. 
    rw [← whole]
    symm
    exact sum_subset (filter_subset ..) fun S _ out =>
      excluded_mode x f earlier zero S (fun yes => out (mem_filter.mpr ⟨mem_univ _,yes⟩))
  let cost (c : ι → E ⊕ V) := |allEntry ends f c|
  have per (S : Finset ι) : |pair S| ≤ (H * max 1 (2/a)^Fintype.card ι) *
      ∑ c ∈ univ.filter (fun c : ι → E ⊕ V => axes c = S), cost c := by
    refine (abs_sum_le_sum_abs ..).trans ?_
    calc ∑ v, |x v * transform (mode S) f v| ≤ H * ∑ v, |transform (mode S) f v| := by
           rw [mul_sum]
           apply sum_le_sum
           intro v _
           rw [abs_mul]
           exact mul_le_mul_of_nonneg_right (bound v) (abs_nonneg _)
         _ ≤ _ := (mul_le_mul_of_nonneg_left (mode_cost ends ap expands S f) hp).trans_eq (mul_assoc ..).symm
  have collapse : ∑ S ∈ good, ∑ c ∈ univ.filter (fun c : ι → E ⊕ V => axes c = S), cost c =
      ∑ c : Column V E earlier, |vecMul f (realMatrix (matrix ends earlier)) c| := by
    rw [sum_fiberwise_eq_sum_filter]
    rw [sum_subtype _ (p := fun c : ι → E ⊕ V => Admissible earlier (axes c))
      (fun c => by simp [good])]
    apply sum_congr rfl
    intro c _
    simp [cost, allEntry, Matrix.vecMul, dotProduct,realMatrix,matrix]
  rw [split, ← collapse, mul_sum]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun S _ => per S)

/-- Finite real conclusion of Lemma 12 for the actual signed box matrix. -/
theorem real_solution (ends : E → V × V) {a : ℝ} (ap : 0 < a)
    (expands : ∀ T : Finset V, 2*T.card ≤ Fintype.card V → a*T.card ≤ ((cut ends T).card : ℝ))
    (earlier : Finset (Finset ι)) (x : (ι → V) → ℝ) (zero : ZeroProjections earlier x)
    {H : ℝ} (hp : 0 ≤ H) (bound : ∀ v, |x v| ≤ H) :
    ∃ y : Column V E earlier → ℝ,
      (realMatrix (matrix ends earlier)).mulVec y = x ∧
      ∀ c, |y c| ≤ H * max 1 (2/a)^Fintype.card ι :=
  (real_box _ _ (by positivity)).mpr (dual ends ap expands earlier x zero hp bound)

omit [Nonempty V] in
/-- Casting a zero integer marginal preserves its explicit fiber sum. -/
theorem cast_zero {earlier : Finset (Finset ι)} {x : (ι → V) → ℤ}
    (zero : ZeroProjections earlier x) : ZeroProjections earlier (fun v => (x v : ℝ)) := by
  intro J hJ u
  simpa only [Int.cast_sum,Int.cast_zero] using congrArg (fun z : ℤ => (z:ℝ)) (zero J hJ u)

/-- The finite integral conclusion once a particular integer solution and the
bounded spanning relations of this concrete matrix are known. -/
theorem bounded_of_relations {J : Type*} [Fintype J]
    (ends : E → V × V) {a : ℝ} (ap : 0 < a)
    (expands : ∀ T : Finset V, 2*T.card ≤ Fintype.card V → a*T.card ≤ ((cut ends T).card : ℝ))
    (earlier : Finset (Finset ι)) (x : (ι → V) → ℤ) (zero : ZeroProjections earlier x)
    {H : ℝ} (hp : 0 ≤ H) (bound : ∀ v, |(x v : ℝ)| ≤ H)
    (W : Matrix (Column V E earlier) J ℤ) (t K : ℕ)
    (sparse : ∀ j, (univ.filter (fun i => W i j ≠ 0)).card ≤ t)
    (height : ∀ i j, |W i j| ≤ K) (kernel : matrix ends earlier * W = 0)
    (span : ∀ v, (realMatrix (matrix ends earlier)).mulVec v = 0 →
      ∃ u, (realMatrix W).mulVec u = v)
    (integral : ∃ z, (matrix ends earlier).mulVec z = x) :
    ∃ z : Column V E earlier → ℤ,
      (matrix ends earlier).mulVec z = x ∧ ∀ c, |(z c : ℝ)| ≤
        H * max 1 (2/a)^Fintype.card ι + ((Icc (-(K:ℤ)) K).card : ℝ)*K*t :=
  bounded_integral (matrix ends earlier) W x (by positivity) t K sparse height kernel span integral
    (dual ends ap expands earlier _ (cast_zero zero) hp bound)

end DesignThresholds.PartiteBox.Tensor
