module

public import DesignThresholds.Bernoulli
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-! Independent thinning on a finite coordinate set with unequal inclusion
probabilities. Inclusion moments are finite polynomial identities. -/
noncomputable section
namespace DesignThresholds.VariableBernoulli
variable {E : Type*} [DecidableEq E]

def weight (Q H : Finset E) (w : E → ℝ) : ℝ :=
  (∏ e ∈ H, w e) * ∏ e ∈ Q \ H, (1 - w e)

def expect (Q : Finset E) (w : E → ℝ) (g : Finset E → ℝ) : ℝ :=
  ∑ H ∈ Q.powerset, weight Q H w * g H

theorem weight_nonneg {Q H : Finset E} (sub : H ⊆ Q) {w : E → ℝ}
    (lo : ∀ e ∈ Q, 0 ≤ w e) (hi : ∀ e ∈ Q, w e ≤ 1) : 0 ≤ weight Q H w :=
  mul_nonneg (Finset.prod_nonneg fun e he => lo e (sub he))
    (Finset.prod_nonneg fun e he => sub_nonneg.mpr (hi e (Finset.mem_sdiff.mp he).1))

theorem sum_weight (Q : Finset E) (w : E → ℝ) : ∑ H ∈ Q.powerset, weight Q H w = 1 := by
  simpa [weight] using (Finset.prod_add w (fun e => 1-w e) Q).symm

theorem expect_contains {R Q : Finset E} (inside : R ⊆ Q) (w : E → ℝ) :
    expect Q w (fun H => if R ⊆ H then 1 else 0) = ∏ e ∈ R, w e := by
  classical
  let miss (e : E) := if e ∈ R then 0 else 1-w e
  have eq (H : Finset E) (_ : H ∈ Q.powerset) :
      weight Q H w * (if R ⊆ H then 1 else 0) =
        (∏ e ∈ H, w e) * ∏ e ∈ Q \ H, miss e := by
    by_cases h : R ⊆ H
    · rw [ite_eq_left h,mul_one]
      unfold weight
      congr 1
      exact Finset.prod_congr rfl fun e he => (ite_eq_right (fun heR => (Finset.mem_sdiff.mp he).2 (h heR))).symm
    · obtain ⟨e,heR,heH⟩ := Finset.not_subset.mp h
      have zero := Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨inside heR,heH⟩) (show miss e = 0 by simp [miss,heR])
      simp [h,zero]
  unfold expect
  rw [Finset.sum_congr rfl eq,← Finset.prod_add]
  calc
    _ = ∏ e ∈ Q, if e ∈ R then w e else 1 := by
      apply Finset.prod_congr rfl
      intro e _
      by_cases h : e ∈ R <;> simp [miss,h]
    _ = _ := by rw [Finset.prod_ite]; simp [Finset.filter_mem_eq_inter, Finset.inter_comm Q R,Finset.inter_eq_left.mpr inside]

theorem expected_count {A : Type*} (Q : Finset E) (w : E → ℝ)
    (objects : Finset A) (req : A → Finset E) (inside : ∀ a ∈ objects, req a ⊆ Q) :
    expect Q w (fun H => ((objects.filter (fun a => req a ⊆ H)).card : ℝ)) =
      ∑ a ∈ objects, ∏ e ∈ req a, w e := by
  classical
  have eq (H : Finset E) : ((objects.filter (fun a => req a ⊆ H)).card : ℝ) =
      ∑ a ∈ objects, if req a ⊆ H then 1 else 0 := by simp
  simp_rw [eq]
  unfold expect
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun a ha => expect_contains (inside a ha) w)

end DesignThresholds.VariableBernoulli
