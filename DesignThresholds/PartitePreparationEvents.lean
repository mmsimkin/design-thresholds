module

public import DesignThresholds.PartiteInstallation
public import DesignThresholds.PreparationEvents

@[expose] public section

/-! The sampled-degree and conditional arm estimates on the original
partite installation law, with the entire role/arm union retained. -/
noncomputable section
open Filter Finset
namespace DesignThresholds.Precover.Partite
open ArmLists

set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 100000

/-- Failure of the final preparation costs at most the probability of failure
of the role service, the conditional history error, and the physical degree
tail. All three tests may depend on the actual installed sample. -/
theorem installationFailure_le_history (q r b M : ℕ) (rq : r<q) {C a : ℝ} (cp : 0≤C) (ap : 0≤a) :
    ∀ᶠ n : ℕ in atTop,∀ (J : Sources q r n b)
      (roleOK : Finset (Fin b×Row q n)→Prop)
      (done : Finset (Fin b×Row q n) → Finset (Bit (Row q n) (Row q n))→Prop)
      {ζ γ β Bstar e₁ e₂ : ℝ} (O : Set (Row q n)) (m : Row q n→ℕ) (Z : Finset (Row q n)),
    0≤e₂ →
    Bernoulli.prob J.roles (C/(n:ℝ)^(q-r)) (fun H => ¬roleOK H)≤e₁ →
    (∀H⊆J.roles,roleOK H → Bernoulli.prob (J.experiment.unread M (listCount n) (fun _ => 0))
      (((n:ℝ)^(q-r))⁻¹) (fun F => ¬done H F)≤e₂) →
    (∀H⊆J.roles,roleOK H → ∀ F⊆J.experiment.unread M (listCount n) (fun _ => 0),done H F →
      (∀ e∈partite q n r,(degree (allInstalled H F) e:ℝ)≤(n:ℝ)^(1/3:ℝ)) →
      Nonempty (Installed q r n ζ γ β Bstar O m Z (allInstalled H F))) →
    installationFailure (q:=q) (r:=r) J.experiment J.roles M (listCount n) (C/(n:ℝ)^(q-r))
      (((n:ℝ)^(q-r))⁻¹) ζ γ β Bstar O m Z ≤e₁+e₂+(n:ℝ)^(-a) := by
  obtain ⟨N,hN⟩ := exists_nat_ge C
  filter_upwards [Installation.partite_degrees b M r q rq cp ap,eventually_ge_atTop (max N 1)] with n tail hn
  intro J roleOK done ζ γ β Bstar e₁ e₂ O m Z cost service history finish
  let arms := J.experiment.unread M (listCount n) (fun _ => 0)
  let p := C/(n:ℝ)^(q-r)
  let p' := ((n:ℝ)^(q-r))⁻¹
  have h1 : 1≤n := by omega
  have one : (1:ℝ)≤n := by exact_mod_cast h1
  have den := one_le_pow₀ (n:=q-r) one
  have pp : 0≤p := div_nonneg cp (by positivity)
  have pp' : p≤1 := (div_le_one (zero_lt_one.trans_le den)).mpr (hN.trans
    ((Nat.cast_le.mpr (by omega : N≤n)).trans (le_self_pow₀ one (Nat.sub_pos_of_lt rq).ne')))
  have pr : 0≤p' := by dsimp [p'];positivity
  have pr' : p'≤1 := inv_le_one_of_one_le₀ den
  let badDegree (K : Finset ((Fin b×Row q n)⊕Bit (Row q n) (Row q n))) :=
    ∃e∈partite q n r,(n:ℝ)^(1/3:ℝ)≤(degree (K.image physical) e:ℝ)
  have bound := tail J.experiment J.roles (Finset.univ : Finset (Fin b)) (by simp)
    (fun i hi => ⟨Finset.mem_univ _,J.legalRoles i hi⟩) J.legalArms
  let AB := (Fin b×Row q n)⊕Bit (Row q n) (Row q n)
  have instances : (fun a b : AB=>Classical.propDecidable (a=b))=(inferInstance : DecidableEq AB) :=
    Subsingleton.elim .. 
  rw [instances] at bound
  unfold installationFailure
  refine preparation_events_on (fun layers=>Nonempty (Installed q r n ζ γ β Bstar O m Z layers))
    J.experiment J.roles M (listCount n) ⟨pp,pp'⟩ ⟨pr,pr'⟩ roleOK
    (fun H F => ¬done H F) badDegree service cost history bound ?_
  intro H sub ok F legal success small
  apply finish H sub ok F legal (not_not.mp success)
  intro f face
  apply le_of_not_ge
  intro high
  apply small
  exact ⟨f,face,by rwa [image_arrays]⟩

end DesignThresholds.Precover.Partite
