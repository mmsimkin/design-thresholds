module

public import DesignThresholds.PhysicalUnion
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! Degree tails after erasing all source tags, including unread list bits. -/
noncomputable section
open Classical
attribute [local instance] Classical.propDecidable
namespace DesignThresholds.VariableBernoulli
variable {E B I : Type*} [DecidableEq E] [DecidableEq B]

theorem expect_product (Q : Finset E) (w a : E → ℝ) :
    expect Q w (fun H => ∏ e ∈ H, a e) = ∏ e ∈ Q, (w e*a e + (1-w e)) := by
  rw [Finset.prod_add,expect]
  apply Finset.sum_congr rfl
  intro H _
  rw [weight,Finset.prod_mul_distrib]
  ring

/-- Exponential Markov on the physical blocks meeting a fixed face. -/
theorem star_tail (T star : Finset B) (w : B → ℝ) (lo : ∀ b ∈ T, 0 ≤ w b) (hi : ∀ b ∈ T, w b ≤ 1)
    (z : ℝ) : prob T w (fun H => z ≤ ((H∩star).card:ℝ)) ≤
      Real.exp ((Real.exp 1-1)*(∑ b ∈ T.filter (· ∈ star), w b)-z) := by
  let a := fun b : B => if b ∈ star then Real.exp 1 else 1
  have prod (H : Finset B) : (∏ b ∈ H, a b) = Real.exp ((H ∩ star).card:ℝ) := by
    simp [a,← Real.exp_natCast_mul]
  have mark := event_bound T lo hi (fun H => z ≤ ((H∩star).card:ℝ)) (fun H => ∏ b ∈ H, a b) (Real.exp z)
    (fun H _ => by rw [prod H]; exact (Real.exp_pos _).le)
    (fun H _ hh => by rw [prod H]; exact Real.exp_le_exp.mpr hh)
  rw [expect_product] at mark
  apply le_of_mul_le_mul_left (a := Real.exp z) _ (Real.exp_pos _)
  apply mark.trans
  rw [← Real.exp_add,show z+((Real.exp 1-1)*_ - z) = (Real.exp 1-1)*(∑ b ∈ T.filter (· ∈ star),w b) by ring,
    Finset.sum_filter,Finset.mul_sum,Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro b hb
    apply add_nonneg _ (sub_nonneg.mpr (hi b hb))
    apply mul_nonneg (lo b hb)
    dsimp [a]; split <;> positivity
  · intro b _
    by_cases hb : b∈star
    · simp only [a,ite_eq_left hb]
      linarith only [Real.add_one_le_exp ((Real.exp 1-1)*w b)]
    · simp [a,hb]

theorem prob_union {K : Type*} (T : Finset B) (w : B → ℝ) (lo : ∀ b ∈ T, 0 ≤ w b)
    (hi : ∀ b ∈ T, w b ≤ 1) (idx : Finset K) (bad : K → Finset B → Prop) :
    prob T w (fun H => ∃ k ∈ idx, bad k H) ≤ ∑ k ∈ idx, prob T w (bad k) := by
  unfold prob expect
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro H hH
  have non := weight_nonneg (Finset.mem_powerset.mp hH) lo hi
  by_cases h : ∃ k ∈ idx, bad k H
  · obtain ⟨k,hk,hh⟩ := h
    have term := Finset.single_le_sum (s := idx) (f := fun k => weight T H w*(if bad k H then 1 else 0))
      (fun k _ => mul_nonneg non (by split <;> norm_num)) hk
    simpa [hh,show ∃ k ∈ idx, bad k H from ⟨k,hk,hh⟩] using term
  · dsimp only
    rw [ite_eq_right h,mul_zero]
    exact Finset.sum_nonneg fun k _ => mul_nonneg non (by split <;> norm_num)

/-- Finite simultaneous bound on the original independent, tagged source
coordinates, for the physical degree of their full union. -/
theorem physical_degree_tail (Q : Finset E) (T : Finset B) (block : E → B) (w : E → ℝ)
    (inside : ∀ i ∈ Q, block i ∈ T) (lo : ∀ i ∈ Q, 0 ≤ w i) (hi : ∀ i ∈ Q, w i ≤ 1)
    (idx : Finset I) (star : I → Finset B) {μ z : ℝ}
    (cost : ∀ j ∈ idx, ∑ b ∈ T.filter (· ∈ star j), (∑ i ∈ Q, if block i=b then w i else 0) ≤ μ) :
    prob Q w (fun H => ∃ j ∈ idx, z ≤ (((H.image block) ∩ star j).card:ℝ)) ≤
      idx.card*Real.exp ((Real.exp 1-1)*μ-z) := by
  let u := unionRate Q block w
  have bounds := unionRate_bounds Q block w lo hi
  let event := fun K : Finset B => ∃ j ∈ idx, z ≤ ((K ∩ star j).card:ℝ)
  have transfer : prob Q w (fun H => event (H.image block)) = prob T u event := by
    unfold prob
    exact expect_physical_union Q T block inside w (fun K => @ite ℝ (event K) (Classical.propDecidable _) 1 0)
  rw [transfer]
  apply (prob_union T u (fun b _ => (bounds b).1) (fun b _ => (bounds b).2.1) idx
    (fun j H => z ≤ ((H∩star j).card:ℝ))).trans
  calc
    _ ≤ ∑ _j ∈ idx, Real.exp ((Real.exp 1-1)*μ-z) := by
      apply Finset.sum_le_sum
      intro j hj
      apply (star_tail T (star j) u (fun b _ => (bounds b).1) (fun b _ => (bounds b).2.1) z).trans
      apply Real.exp_le_exp.mpr
      gcongr
      · exact sub_nonneg.mpr (Real.one_le_exp (by norm_num))
      · exact (Finset.sum_le_sum (fun b _ => (bounds b).2.2)).trans (cost j hj)
    _ = _ := by simp

end DesignThresholds.VariableBernoulli
