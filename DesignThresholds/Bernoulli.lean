module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Finite binomial sampling. This polynomial has the probability interpretation for
0 ≤ p ≤ 1. The two finite identities themselves hold at all real p. -/
noncomputable section
namespace DesignThresholds.Bernoulli

variable {E : Type*} [DecidableEq E]

def weight (Q H : Finset E) (p : ℝ) : ℝ :=
  p ^ H.card * (1 - p) ^ (Q \ H).card

/-- Sum over labelled subsets of Q. The event is allowed to be noncomputable. -/
def prob (Q : Finset E) (p : ℝ) (event : Finset E → Prop) : ℝ := by
  classical
  exact ∑ H ∈ Q.powerset.filter event, weight Q H p

theorem sum_weight (Q : Finset E) (p : ℝ) :
    ∑ H ∈ Q.powerset, weight Q H p = 1 := by
  have h := Finset.prod_add (fun _ : E => p) (fun _ : E => 1 - p) Q
  simpa [weight, Finset.prod_const, show p + (1 - p) = 1 by ring] using h.symm

theorem prob_true (Q : Finset E) (p : ℝ) :
    prob Q p (fun _ => True) = 1 := by
  simpa [prob] using sum_weight Q p

/-- Absence of every block in a prescribed subset. In the lower bound,
take B to be a face star, or the union of two stars. -/
theorem prob_avoid {B Q : Finset E} (p : ℝ) (hB : B ⊆ Q) :
    prob Q p (fun H => Disjoint H B) = (1 - p) ^ B.card := by
  classical
  unfold prob
  have sets : @Finset.filter _ (fun H => Disjoint H B) (fun _ => Classical.propDecidable _) Q.powerset = (Q \ B).powerset := by
    ext H
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨h, hd⟩ e he
      exact Finset.mem_sdiff.mpr ⟨h he, Finset.disjoint_left.mp hd he⟩
    · intro h
      exact ⟨fun _ he => (Finset.mem_sdiff.mp (h he)).1, Finset.disjoint_left.mpr
        (fun _ he => (Finset.mem_sdiff.mp (h he)).2)⟩
  rw [sets]
  calc
    _ = ∑ H ∈ (Q \ B).powerset, weight (Q \ B) H p * (1 - p) ^ B.card := by
      refine Finset.sum_congr rfl ?_
      intro H hH
      have hs := Finset.mem_powerset.mp hH
      have hq : H ⊆ Q := fun _ he => (Finset.mem_sdiff.mp (hs he)).1
      have hc : (Q \ H).card = ((Q \ B) \ H).card + B.card := by
        rw [Finset.card_sdiff_of_subset hq, Finset.card_sdiff_of_subset hs]
        have hle := Finset.card_le_card hs
        rw [Finset.card_sdiff_of_subset hB] at hle ⊢
        have := Finset.card_le_card hB
        omega
      simp only [weight, hc, pow_add, mul_assoc]
    _ = _ := by rw [← Finset.sum_mul, sum_weight, one_mul]

end DesignThresholds.Bernoulli
