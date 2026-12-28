module

public import DesignThresholds.IntegralBox
public import Mathlib.Algebra.BigOperators.Finprod

@[expose] public section

/-! The signed columns in Appendix A.2. The coordinate type indexes the parts of
the current face type. The members of `earlier` are its intersections with the
earlier face types. A column chooses an indexed graph edge or a vertex independently
in each coordinate. Only the edge coordinates enter the admissibility test. -/

noncomputable section
namespace DesignThresholds.PartiteBox.Tensor
open Finset Matrix
open scoped Classical
variable {ι V E : Type*} [Fintype ι]

def axes (c : ι → E ⊕ V) : Finset ι := univ.filter (fun i => (c i).isLeft)

def Admissible (earlier : Finset (Finset ι)) (S : Finset ι) : Prop :=
  ∀ J ∈ earlier, ¬ S ⊆ J

abbrev Column (V E : Type*) {ι : Type*} [Fintype ι] (earlier : Finset (Finset ι)) :=
  {c : ι → E ⊕ V // Admissible earlier (axes c)}

/-- Signed endpoint difference, or a single unit. Loops give a zero column factor. -/
def entry (ends : E → V × V) (v : V) : E ⊕ V → ℤ
  | .inl e => (if (ends e).2 = v then 1 else 0) - (if (ends e).1 = v then 1 else 0)
  | .inr u => if u = v then 1 else 0

def matrix (ends : E → V × V) (earlier : Finset (Finset ι)) :
    Matrix (ι → V) (Column V E earlier) ℤ :=
  fun x c => ∏ i, entry ends (x i) (c.val i)

def ZeroProjections {R : Type*} [AddCommMonoid R] [Fintype V]
    (earlier : Finset (Finset ι)) (x : (ι → V) → R) : Prop :=
  ∀ J ∈ earlier, ∀ u : J → V, ∑ v ∈ univ.filter (fun v : ι → V => (fun i : J => v i) = u), x v = 0

end DesignThresholds.PartiteBox.Tensor
