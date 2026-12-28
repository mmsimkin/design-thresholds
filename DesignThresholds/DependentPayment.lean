module

public import DesignThresholds.DependentInstalled
public import DesignThresholds.AuxiliaryParameters
public import DesignThresholds.OrdinaryInstallation

@[expose] public section

/-! Payment for the physical role, arm, pivot and final bulk samples. -/
noncomputable section
namespace DesignThresholds.Dependent
open Finset Filter ArmLists Bernoulli
open scoped Classical

def layeredFailure {V Ω : Type} [DecidableEq V] (w : Ω→ℝ) (U : Finset Ω) (P : Ω→Finset (Finset V))
    (Q F Z layers : Finset (Finset V)) (m : Finset V→ℕ) (pPre pBulk : ℝ) :=
  ∑x∈U,w x*expect Q pPre (fun B=>prob Q pBulk (fun H=>¬Robust.Decomposes F Z m (P x∪B∪H∪layers)))

theorem pay_decomposition {V Ω I X S : Type} [DecidableEq V] [DecidableEq I]
    (w : Ω→ℝ) (U : Finset Ω) (P : Ω→Finset (Finset V)) (nn : ∀x∈U,0≤w x)
    (Q F Z : Finset (Finset V)) (m : Finset V→ℕ) (ready : Finset (Finset V)→Prop)
    {ids M L d n : ℕ} (bd : Finset V→Finset I) (J : Installation I (Finset V) X S)
    (roles : Finset (Fin ids×Finset V)) (roleIn : ∀i∈roles,i.2∈Q)
    (armIn : ∀i∈J.host,i.1∈bd i.2 ∧ i.2∈Q) (width : ∀t∈Q,(bd t).card≤d)
    {u v l k p a : ℝ} (hn : 2≤n)
    (prices : (0≤u ∧ u≤1) ∧ (0≤v ∧ v≤1) ∧ (0≤l ∧ l≤1) ∧ (0≤k ∧ k≤1) ∧
        p≤1 ∧ l+ids*u+d*M*L*v+k≤p)
    (prep : expect roles u (fun H=>prob (J.unread M L (fun _=>0)) v
      (fun A=>¬ready (Precover.allInstalled H A))) ≤ (n:ℝ)^(-(a+1)))
    (finish : ∀layers,ready layers → layeredFailure w U P Q F Z layers m l k ≤ mass w U*(n:ℝ)^(-(a+1))) :
    failure w U P Q F Z m p ≤ mass w U*(n:ℝ)^(-a) := by
  obtain ⟨rprice,arm,pivot,last,top,paid⟩ := prices
  have cmp := installed_failure Q (Robust.Decomposes F Z m) ready
    (fun _ _ sub ⟨Y,h,deg⟩=>⟨Y,h.trans (sdiff_subset_sdiff sub Subset.rfl),deg⟩)
    J roles (univ : Finset (Fin ids)) bd M L d rprice arm pivot last top
    (fun i hi=>⟨mem_univ _,roleIn i hi⟩) armIn width
    (by simpa only [card_univ,Fintype.card_fin] using paid) prep w U P nn
    (Real.rpow_nonneg (Nat.cast_nonneg n) (-(a+1))) finish
  exact cmp.trans (mul_le_mul_of_nonneg_left (two_errors hn a) (mass_nonneg nn))

end DesignThresholds.Dependent
