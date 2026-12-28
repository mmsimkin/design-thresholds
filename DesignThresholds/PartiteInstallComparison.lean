module

public import DesignThresholds.PartiteInstalled
public import DesignThresholds.InstalledComparison

@[expose] public section

/-! The tagged preliminary experiments and comparison with the partite physical
block draw. Role and arm copies of a block count once in the final set. -/
noncomputable section
open scoped Classical
namespace DesignThresholds.Precover.Partite
open Finset ArmLists
variable {n q r : ℕ}

/-- The probability that the two preliminary sampled arrays have no valid
installed physical configuration. The actual tagged products and pool
multiplicities remain visible. -/
def installationFailure {I R X S : Type*} [DecidableEq I] [DecidableEq R]
    (J : Installation I (Row q n) X S) (roles : Finset (R×Row q n)) (M L : ℕ)
    (pRole pArm ζ γ β Bstar : ℝ) (O : Set (Row q n)) (m : Row q n→ℕ) (Z : Finset (Row q n)) :=
  Bernoulli.expect roles pRole (fun H => Bernoulli.prob (J.unread M L (fun _ => 0)) pArm
    (fun F => ¬Nonempty (Installed q r n ζ γ β Bstar O m Z (allInstalled H F))))

theorem installed_comparison {I R X S : Type*} [DecidableEq I] [DecidableEq R]
    (J : Installation I (Row q n) X S) (roles : Finset (R×Row q n)) (ids : Finset R)
    (bd : Row q n→Finset I) (M L d : ℕ) {pRole pArm pMain pAux p ζ γ β Bstar e₁ e₂ : ℝ}
    (pr : 0≤pRole ∧ pRole≤1) (pa : 0≤pArm ∧ pArm≤1) (pm : 0≤pMain ∧ pMain≤1)
    (px : 0≤pAux ∧ pAux≤1) (top : p≤1)
    (roleIn : ∀ i∈roles,i.1∈ids ∧ i.2∈partite q n q)
    (armIn : ∀ i∈J.host,i.1∈bd i.2 ∧ i.2∈partite q n q) (width : ∀ t∈partite q n q,(bd t).card≤d)
    (budget : pMain+ids.card*pRole+d*M*L*pArm+pAux≤p)
    (O : Set (Row q n)) (m : Row q n→ℕ) (Z : Finset (Row q n))
    (prep : installationFailure (q:=q) (r:=r) J roles M L pRole pArm ζ γ β Bstar O m Z≤e₁)
    (eb : 0≤e₂)
    (finish : ∀ layers,Nonempty (Installed q r n ζ γ β Bstar O m Z layers) → finalFailure q r m Z layers pMain pAux≤e₂) :
    1-(e₁+e₂) ≤ Bernoulli.prob (partite q n q) p (Robust.Decomposes (partite q n r) Z m) := by
  apply installed_comparison_on (partite q n q) (Robust.Decomposes (partite q n r) Z m)
    (fun B=>Nonempty (Installed q r n ζ γ β Bstar O m Z B)) _ J roles ids bd M L d pr pa pm px top
    roleIn armIn width budget prep eb finish
  intro H K sub ok
  obtain ⟨Y,part,cov⟩ := ok
  exact ⟨Y,fun _ ht => mem_sdiff.mpr ⟨sub (mem_sdiff.mp (part ht)).1,(mem_sdiff.mp (part ht)).2⟩,cov⟩

end DesignThresholds.Precover.Partite
