module

public import DesignThresholds.Basic
public import DesignThresholds.Bernoulli
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! Proposed formal specifications for Theorem 1. A definition of a proposition is
not a proof. The quantified tail formulation is equivalent to the two limits in §1. -/
noncomputable section
namespace DesignThresholds

def ordinaryProb (q r lam n : ℕ) (p : ℝ) : ℝ :=
  Bernoulli.prob (ordinary n q) p (Solvable (ordinary n r) lam)

def partiteProb (q r lam n : ℕ) (p : ℝ) : ℝ :=
  Bernoulli.prob (partite q n q) p (Solvable (partite q n r) lam)

/-- c is s! in the ordinary case and 1 in the partite case. -/
def rate (s n : ℕ) (c x : ℝ) : ℝ :=
  c * x * Real.log (n : ℝ) / (n : ℝ) ^ s

/-- A pointwise-in-n success condition on both sides of the threshold.
For a general p the condition between the two bounds is vacuous, as intended. -/
def SharpAt (s r n : ℕ) (c psi err : ℝ) (success : ℝ → ℝ) : Prop :=
  ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
    (p ≤ rate s n c ((r : ℝ) - psi) → success p ≤ err) ∧
    (rate s n c ((r : ℝ) + psi) ≤ p → 1 - err ≤ success p)

def OrdinarySharp (q r lam : ℕ) : Prop :=
  ∀ psi : ℝ, 0 < psi → psi < (r : ℝ) →
  ∀ err : ℝ, 0 < err →
  ∃ N : ℕ, ∀ n ≥ N, Admissible q r lam n →
    SharpAt (q-r) r n ((q-r).factorial : ℝ) psi err (ordinaryProb q r lam n)

def PartiteSharp (q r lam : ℕ) : Prop :=
  ∀ psi : ℝ, 0 < psi → psi < (r : ℝ) →
  ∀ err : ℝ, 0 < err →
  ∃ N : ℕ, ∀ n ≥ N,
    SharpAt (q-r) r n 1 psi err (partiteProb q r lam n)

/-- The main goal. The two settings are separate conjuncts, with independent proofs. -/
def MainTarget : Prop :=
  ∀ q r lam : ℕ, 1 ≤ r → r < q → 1 ≤ lam →
    OrdinarySharp q r lam ∧ PartiteSharp q r lam

end DesignThresholds
