module

public import DesignThresholds.StockLoads
public import DesignThresholds.BoxStock

@[expose] public section

/-! Solve one face type while preserving every earlier type. Both the signed
choice and its projections are taken on the same fixed list of full tuples. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset PartiteBox
open scoped Classical
variable {ι : Type} [Fintype ι]

def crossBudget (q r B : ℕ) := 2^q*2^r*(B+spill r B)+2^r

theorem dense_stage (k r : ℕ) (I : Finset ι) (done : Finset (Finset ι))
    (rank : I.card=r) (ranks : ∀ J∈done,J.card=r) (unseen : I∉done)
    (size : 2≤Fintype.card (Tower.graph k).Node)
    (C : (I→(Tower.graph k).Node)→ℕ) (B : ℕ) (line : lineBound C B) :
    ∃ L : (ι→(Tower.graph k).Node)→ℕ,
      (∀ u,project I L u≤C u+spill r B) ∧
      (∀ J : Finset ι,J.card=r → J≠I → ∀ u,project J L u≤crossBudget (Fintype.card ι) r B) ∧
      ∀ x : Rows ι (Tower.graph k).Node ℤ,Compatible r x → (∀ J∈done,∀ u,x J u=0) →
        (∀ u,|x I u|≤C u) → ∃ y : (ι→(Tower.graph k).Node)→ℤ,
          (∀ b,|y b|≤L b) ∧ (∀ u,project I y u=x I u) ∧ (∀ J∈done,∀ u,project J y u=0) := by
  letI : Nonempty (Tower.graph k).Node := ⟨(Tower.graph k).top 0⟩
  obtain ⟨stock,allowed,load,fill⟩ := box_stock k (previous I done)
    (previous_proper unseen (fun J h => rank.trans (ranks J h).symm)) C B size line
  simp only [Fintype.card_coe,rank] at load
  obtain ⟨exts,mixed⟩ := choose_extensions stock C B (spill r B) line load
  refine ⟨unsigned stock exts,fun u => (same_type_unsigned stock exts u).le.trans (load u),?_,?_⟩
  · intro J hj ne u
    let w := full J u
    have eq : (fun i : J => w i)=u := funext (full_eq J u)
    simpa only [rank,eq,crossBudget] using mixed J (hj.trans rank.symm) ne w
  · intro x compatible solved bound
    obtain ⟨z,unit,eq⟩ := fill (x I) (residual_zero rank ranks x compatible solved) bound
    refine ⟨signed stock exts z,signed_bound stock exts z unit,fun u => (same_type stock exts z u).trans (eq u),?_⟩
    intro J hJ
    exact earlier_type stock exts z J (fun t => allowed t _ (mem_image_of_mem (inside I) hJ))

end DesignThresholds.PartiteList
