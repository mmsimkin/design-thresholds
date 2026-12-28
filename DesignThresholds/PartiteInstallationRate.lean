module

public import DesignThresholds.PartiteSources
public import DesignThresholds.OrdinarySources

@[expose] public section

/-! Reduction of the partite installation probability to its conditional
arm estimate on each individual decoded role draw. -/
noncomputable section
namespace DesignThresholds.Precover.Partite.Sources
open Finset Filter Switch Shared ArmLists
open scoped Classical
set_option synthInstance.maxSize 512
variable {q r : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Zero A]

/-- The conditional machine may depend on the service chosen from H. Its
unread pool and the actual sampled array in the final event are fixed before H. -/
theorem physical_installation_rate (sw : Switch.Pattern q r A) (hr : 0<r) (rq : r<q) {ν : ℝ} (vp : 0<ν) :
    ∃ ω : ℝ,0<ω ∧ ∀ σ D₀ : ℝ,0<σ → 0<D₀ → ∃ C : ℝ,0<C ∧ ∀ a δ : ℝ,0<a → 0<δ → ∀ M : ℕ,
    ∀ᶠ n : ℕ in atTop,∀ (full Z : Finset (Row q n)) (x : Row q n→Mask.Outcome (Mask.Palette q r)) (col : Mask.Palette q r)
      (O : Set (Row q n)) (m : Row q n→ℕ) (ζ γ β Bstar : ℝ),
      let vertices := Mask.Partite.vertices full x
      let U := Mask.Partite.slots full x col
      let host := Mask.Partite.host q r full Z x
      let J := physical sw host (filter_subset ..)
      let D := D₀*(n:ℝ)^(q-r)
      σ*(n:ℝ)^r≤U.card → (U.card:ℝ)≤(n:ℝ)^r → vertices.card≤(q.choose r)*U.card → U⊆vertices →
      (∀v∈vertices,(1-ω)*D≤(Greedy.through (powersetCard r) host v).card ∧
        ((Greedy.through (powersetCard r) host v).card:ℝ)≤D) →
      (∀H⊆J.roles,∀ _draw : Prepared (univ : Finset (Role sw)) (powersetCard r) host (decoded sw H) U.card D ν (Pruning.serviceConstant (q.choose r)),
        Bernoulli.prob (J.experiment.unread M (listCount n) (fun _=>0)) (((n:ℝ)^(q-r))⁻¹) (fun F =>
          (∀ f∈partite q n r,(degree (allInstalled H F) f:ℝ)≤(n:ℝ)^(1/3:ℝ)) ∧
          ¬Nonempty (Installed q r n ζ γ β Bstar O m Z (allInstalled H F)))≤(n:ℝ)^(-(a+1))) →
      installationFailure (q:=q) (r:=r) J.experiment J.roles M (listCount n) (C/(n:ℝ)^(q-r))
        (((n:ℝ)^(q-r))⁻¹) ζ γ β Bstar O m Z≤δ*(n:ℝ)^(-a) := by
  obtain ⟨ω,wp,service⟩ := physical_role_preparation sw hr rq vp
  refine ⟨ω,wp,?_⟩
  intro σ D₀ sp dp
  obtain ⟨C,cp,bound⟩ := service σ D₀ sp dp
  refine ⟨C,cp,?_⟩
  intro a δ ap δp M
  filter_upwards [bound (a+1),installationFailure_le_history q r (Fintype.card (Role sw)) M rq cp.le
    (by linarith only [ap] : 0≤a+1),OrdinarySources.small_errors (a:=a) δp] with n prep sum sumSmall
  intro full Z x col O m ζ γ β Bstar vertices U host J D lower upper cap slots degrees armEstimate
  let ready (H : Finset (Fin (Fintype.card (Role sw)) × Row q n)) :=
    Nonempty (Prepared (univ : Finset (Role sw)) (powersetCard r) host (decoded sw H) U.card D ν (Pruning.serviceConstant (q.choose r)))
  let done (H : Finset (Fin (Fintype.card (Role sw)) × Row q n)) (F : Finset (Bit (Row q n) (Row q n))) :=
    ¬((∀ f∈partite q n r,(degree (allInstalled H F) f:ℝ)≤(n:ℝ)^(1/3:ℝ)) ∧
        ¬Nonempty (Installed q r n ζ γ β Bstar O m Z (allInstalled H F)))
  have roleBound := prep full Z x col lower upper cap slots degrees
  apply le_trans _ sumSmall
  apply sum J ready done O m Z (Real.rpow_nonneg (Nat.cast_nonneg _) _) roleBound
  · intro H sub yes
    simpa only [done,not_not] using armEstimate H sub yes.some
  · intro H _ _ F _ ok low
    exact by_contra fun bad => ok ⟨low,bad⟩

end DesignThresholds.Precover.Partite.Sources
