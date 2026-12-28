module

public import DesignThresholds.BulkBalls

@[expose] public section

/-! Exponential tails for physical block counts from independent categorical
outcomes. The tests cover available main blocks, physical codegrees and
reserve degrees at designated copies in the logarithmic bulk packing. -/
noncomputable section
open Classical
namespace DesignThresholds.Bulk.Product
variable {E : Type*} [Fintype E] [DecidableEq E] {Ω : E → Type*} [∀ i, Fintype (Ω i)] (L : Law Ω)

def countMean (test : ∀ i, Finset (Ω i)) := ∑ i, ∑ o ∈ test i, L.p i o

/-- Positive and negative tilts. Each test observes the entire categorical
outcome at its physical block. -/
theorem indicator_tilt (test : ∀ i, Finset (Ω i)) (t z : ℝ) :
    prob L (fun x => t*z ≤ t*(sampled test x).card) ≤ Real.exp ((Real.exp t-1)*countMean L test-t*z) := by
  classical
  let X (i : E) (o : Ω i) : ℝ := if o ∈ test i then 1 else 0
  let a (i : E) (o : Ω i) := L.p i o*Real.exp (t*X i o)
  have moment (i) : ∑ o, a i o ≤ Real.exp ((Real.exp t-1)*(∑ o ∈ test i,L.p i o)) := by
    have point (o) : a i o = L.p i o+(Real.exp t-1)*(if o ∈ test i then L.p i o else 0) := by
      by_cases h : o ∈ test i <;> simp [a,X,h]
      ring
    simp_rw [point]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,L.total]
    simp only [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    linarith only [Real.add_one_le_exp ((Real.exp t-1)*∑ o ∈ test i,L.p i o)]
  have mark (x) : (@ite ℝ (t*z ≤ t*(sampled test x).card) (Classical.propDecidable _) (∏ i,L.p i (x i)) 0)*
      Real.exp (t*z) ≤ ∏ i,a i (x i) := by
    by_cases h : t*z ≤ t*(sampled test x).card
    · rw [ite_eq_left h]
      apply (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (Finset.prod_nonneg fun i _ => L.nonneg i _)).trans_eq
      have count : ((sampled test x).card:ℝ) = ∑ i,X i (x i) := by simp [sampled,X]
      rw [count,Finset.mul_sum,Real.exp_sum,← Finset.prod_mul_distrib]
    · rw [ite_eq_right h,zero_mul]
      exact Finset.prod_nonneg (fun i _ => mul_nonneg (L.nonneg ..) (Real.exp_pos _).le)
  have m := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => mark x)
  rw [← Finset.sum_mul,← Fintype.prod_sum] at m
  apply le_of_mul_le_mul_right (a := Real.exp (t*z)) _ (Real.exp_pos _)
  unfold prob
  apply m.trans
  apply (Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg (fun o _ => mul_nonneg (L.nonneg ..) (Real.exp_pos _).le)) (fun i _ => moment i)).trans_eq
  rw [← Real.exp_sum,← Finset.mul_sum,← Real.exp_add]
  congr 1; dsimp [countMean]; ring

/-- Upper or lower errors in a simultaneous family of counts may use
different tilts and thresholds. No independence between tests is required. -/
theorem simultaneous_counts {I : Type*} (tests : Finset I) (hit : I → ∀ i, Finset (Ω i))
    (t z : I → ℝ) (bad : I → (∀ i, Ω i) → Prop)
    (deviates : ∀ j ∈ tests, ∀ x, bad j x → t j*z j ≤ t j*(sampled (hit j) x).card) :
    prob L (fun x => ∃ j ∈ tests, bad j x) ≤
      ∑ j ∈ tests,Real.exp ((Real.exp (t j)-1)*countMean L (hit j)-t j*z j) := by
  apply (prob_cover L tests _ bad (fun _ h => h)).trans
  apply Finset.sum_le_sum
  intro j hj
  exact (prob_le_of_imp L _ _ (deviates j hj)).trans (indicator_tilt L (hit j) (t j) (z j))

end DesignThresholds.Bulk.Product
