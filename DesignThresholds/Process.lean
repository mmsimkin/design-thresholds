module

public import DesignThresholds.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
Separate specification for Appendix B. Each bijection gives every physical block a
different rank between 0 and |Q| - 1. We test all prefixes, avoiding a convention
for the first time of an impossible event.
-/
noncomputable section
namespace DesignThresholds.Process

variable {V : Type*} [DecidableEq V]

def initial (Q : Finset (Finset V)) (order : ↥Q ≃ Fin Q.card) (k : ℕ) :
    Finset (Finset V) :=
  (Q.attach.filter (fun t => (order t).val < k)).image Subtype.val

def Good (Q F : Finset (Finset V)) (lam : ℕ) (order : ↥Q ≃ Fin Q.card) : Prop :=
  ∀ k ≤ Q.card, (∀ e ∈ F, lam ≤ degree (initial Q order k) e) →
    Solvable F lam (initial Q order k)

theorem iff_at_each_prefix {Q F : Finset (Finset V)} {lam : ℕ}
    {order : ↥Q ≃ Fin Q.card} (h : Good Q F lam order) (k : ℕ) (hk : k ≤ Q.card) :
    Solvable F lam (initial Q order k) ↔
      ∀ e ∈ F, lam ≤ degree (initial Q order k) e :=
  ⟨min_degree_of_solvable, h k hk⟩

/-- Uniform probability over all assignments of ranks. -/
def fraction (Q F : Finset (Finset V)) (lam : ℕ) : ℝ := by
  classical
  let orders : Finset (↥Q ≃ Fin Q.card) := Finset.univ
  exact ((orders.filter (Good Q F lam)).card : ℝ) / (orders.card : ℝ)

def HittingTarget : Prop :=
  ∀ q r lam : ℕ, 1 ≤ r → r < q → 1 ≤ lam →
  ∀ err : ℝ, 0 < err → ∃ N : ℕ, ∀ n ≥ N,
    (Admissible q r lam n →
      1 - err ≤ fraction (ordinary n q) (ordinary n r) lam) ∧
    1 - err ≤ fraction (partite q n q) (partite q n r) lam

end DesignThresholds.Process
