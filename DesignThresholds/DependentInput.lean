module

public import DesignThresholds.DependentStars
public import DesignThresholds.BulkBallRate
public import DesignThresholds.Robust

@[expose] public section

/-! Proposition 16 under the Appendix B exposure condition. Finite weights
describe the full conditional law of the main physical blocks. The auxiliary
Bernoulli source is independent of these weights. -/
noncomputable section
namespace DesignThresholds.Dependent
open Finset Filter
open scoped Classical

def auxiliaryRate (s n : ℕ) (C : ℝ) := C*Bulk.bulkScale n/(n:ℝ)^s

def failure {V Ω : Type*} [DecidableEq V] (w : Ω→ℝ) (U : Finset Ω) (P : Ω→Finset (Finset V))
    (blocks faces Z : Finset (Finset V)) (m : Finset V→ℕ) (p : ℝ) :=
  ∑x∈U,w x*Bernoulli.prob blocks p (fun H=>¬Robust.Decomposes faces Z m (P x∪H))

def Input (vertex : ℕ→Type) [∀n,DecidableEq (vertex n)] (ambient : ∀n,ℕ→Finset (Finset (vertex n)))
    (classes : ∀n,Finset (Finset (vertex n))) (congruent : ∀n,(Finset (vertex n)→ℕ)→Prop) (q r lam : ℕ) : Prop :=
  ∀ a b K τ : ℝ,0<a → 0<b → 0<K → 0<τ → ∃ ζ > (0:ℝ),∃ C > (0:ℝ),∀ᶠ n : ℕ in atTop,
    ∀ (O : Set (Finset (vertex n))) (m : Finset (vertex n)→ℕ) (Z : Finset (Finset (vertex n))),
    Robust.Instance (ambient n) (classes n) q r lam n ζ O m Z → congruent n m →
    ∀ {Ω : Type} (w : Ω→ℝ) (U : Finset Ω) (P : Ω→Finset (Finset (vertex n))),
    (∀x∈U,0≤w x) → (∀x∈U,P x⊆ambient n q) →
    Exposure w U P (ambient n q) (starFamily (ambient n q) (ambient n r)) (τ*(n:ℝ)^(q-r)) (K*Real.log n/(n:ℝ)^(q-r)) →
    (∀x∈U,0<w x → ∀e∈ambient n r,0<m e → b*Real.log n≤degree (P x) e) →
    failure w U P (ambient n q) (ambient n r) Z m (auxiliaryRate (q-r) n C)≤mass w U*(n:ℝ)^(-a)

def OrdinaryInput (q r lam : ℕ) := Input Fin ordinary (fun _=>{univ}) (Robust.OrdinaryDivisible q r) q r lam
def PartiteInput (q r lam : ℕ) := Input (fun n=>Fin q×Fin n) (partite q) (Robust.partClasses q) (Robust.Balanced q r) q r lam

end DesignThresholds.Dependent
