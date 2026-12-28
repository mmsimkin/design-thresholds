module

public import DesignThresholds.OrdinaryInstallation
public import DesignThresholds.ArmDegreeRate

@[expose] public section

/-! Combine role preparation, the role-dependent arm process, and the full
physical union degree event without exposing unused lists to the process. -/
noncomputable section
open Classical Finset
namespace DesignThresholds.Precover
open ArmLists
variable {n q r : ℕ} {I R X S : Type*} [DecidableEq I] [DecidableEq R]

/-- Split the installation error on the two original physical arrays. The
conditional arm failure bound is required only after successful role draws.
The third event is measured unconditionally on the full original experiment. -/
theorem preparation_events_on {B : Type*} [DecidableEq B] (event : Finset B→Prop) (J : Installation I B X S) (roles : Finset (R×B))
    (M L : ℕ) {pRole pArm eR eA eG : ℝ} (pr : 0≤pRole ∧ pRole≤1) (pa : 0≤pArm ∧ pArm≤1)
    (ready : Finset (R×B)→Prop)
    (badArm : Finset (R×B) → Finset (Bit I B) → Prop)
    (badGlobal : Finset ((R×B) ⊕ Bit I B) → Prop)
    (role : Bernoulli.prob roles pRole (fun H => ¬ready H) ≤ eR) (ap : 0≤eA)
    (arm : ∀ H⊆roles, ready H → Bernoulli.prob (J.unread M L (fun _ => 0)) pArm (badArm H)≤eA)
    (global : VariableBernoulli.prob (J.sources roles M L) (sourceRate pRole pArm) badGlobal ≤eG)
    (complete : ∀ H⊆roles, ready H → ∀ F⊆J.unread M L (fun _ => 0), ¬badArm H F →
      ¬badGlobal (H.disjSum F) → event (allInstalled H F)) :
    Bernoulli.expect roles pRole (fun H=>Bernoulli.prob (J.unread M L (fun _=>0)) pArm (fun F=>¬event (allInstalled H F))) ≤ eR+eA+eG := by
  let Q := J.unread M L (fun _ => 0)
  let fail (H : Finset (R×B)) (F : Finset (Bit I B)) := ¬ event (allInstalled H F)
  let g (H : Finset (R×B)) := Bernoulli.prob Q pArm (fun F => badGlobal (H.disjSum F))
  let rb (H : Finset (R×B)) : ℝ := if ¬ready H then 1 else 0
  have localRate (H : Finset (R×B)) (hH : H⊆roles) :
      Bernoulli.prob Q pArm (fail H) ≤ rb H+eA+g H := by
    by_cases ok : ready H
    · have union : Bernoulli.prob Q pArm (fail H) ≤ Bernoulli.prob Q pArm (badArm H)+g H := by
        unfold g
        rw [← Bernoulli.expect_indicator,← Bernoulli.expect_indicator,← Bernoulli.expect_indicator,
          ← Bernoulli.expect_add]
        apply Bernoulli.expect_mono Q pa.1 pa.2
        intro F hF
        by_cases failure : fail H F
        · have bad : badArm H F ∨ badGlobal (H.disjSum F) := by
            by_contra! both
            exact failure (complete H hH ok F hF both.1 both.2)
          rcases bad with a|b <;> by_cases x : badArm H F <;> by_cases y : badGlobal (H.disjSum F) <;>
            simp_all
        · by_cases a : badArm H F <;> by_cases b : badGlobal (H.disjSum F) <;> simp [failure,a,b]
      simpa [rb,ok] using union.trans (add_le_add_left (arm H hH ok) (g H))
    · have bound := Bernoulli.prob_mono_event (host:=Q) pa.1 pa.2 (A:=fail H) (B:=fun _ => True) (fun _ _ _ => trivial)
      have nn : 0 ≤ g H := sum_nonneg (fun _ _ => Bernoulli.weight_nonneg pa.1 pa.2)
      rw [Bernoulli.prob_true] at bound
      simp [rb,ok]
      linarith only [bound,ap,nn]
  have joint : Bernoulli.expect roles pRole g = VariableBernoulli.prob (J.sources roles M L)
      (sourceRate pRole pArm) badGlobal := by
    let stat := fun F => @ite ℝ (badGlobal F) (Classical.propDecidable _) 1 0
    have pair := independent_arrays roles Q pRole pArm stat
    apply Eq.trans _ pair.symm
    apply Bernoulli.expect_congr
    intro H _
    dsimp [g,stat]
    rw [← Bernoulli.expect_indicator]
  change Bernoulli.expect roles pRole (fun H => Bernoulli.prob Q pArm (fail H)) ≤ _
  apply (Bernoulli.expect_mono roles pr.1 pr.2 localRate).trans
  rw [Bernoulli.expect_add,Bernoulli.expect_add,Bernoulli.expect_const,joint]
  have first : Bernoulli.expect roles pRole rb = Bernoulli.prob roles pRole (fun H => ¬ready H) :=
    Bernoulli.expect_indicator .. 
  linarith only [role,first,global]

/-- Split the installation error on the two original physical arrays. The
conditional arm failure bound is required only after successful role draws.
The third event is measured unconditionally on the full original experiment. -/
theorem preparation_events (J : Installation I (Finset (Fin n)) X S) (roles : Finset (R×Finset (Fin n)))
    (M L : ℕ) {pRole pArm ζ γ β eR eA eG : ℝ} (pr : 0≤pRole ∧ pRole≤1) (pa : 0≤pArm ∧ pArm≤1)
    (O : Set (Finset (Fin n))) (m : Finset (Fin n)→ℕ) (Z : Finset (Finset (Fin n)))
    (ready : Finset (R×Finset (Fin n))→Prop)
    (badArm : Finset (R×Finset (Fin n)) → Finset (Bit I (Finset (Fin n))) → Prop)
    (badGlobal : Finset ((R×Finset (Fin n)) ⊕ Bit I (Finset (Fin n))) → Prop)
    (role : Bernoulli.prob roles pRole (fun H => ¬ready H) ≤ eR) (ap : 0≤eA)
    (arm : ∀ H⊆roles, ready H → Bernoulli.prob (J.unread M L (fun _ => 0)) pArm (badArm H)≤eA)
    (global : VariableBernoulli.prob (J.sources roles M L) (sourceRate pRole pArm) badGlobal ≤eG)
    (complete : ∀ H⊆roles, ready H → ∀ F⊆J.unread M L (fun _ => 0), ¬badArm H F →
      ¬badGlobal (H.disjSum F) → Nonempty (Installed q r n ζ γ β O m Z (allInstalled H F))) :
    installationFailure (q:=q) (r:=r) J roles M L pRole pArm ζ γ β O m Z ≤ eR+eA+eG := by
  exact preparation_events_on (fun layers=>Nonempty (Installed q r n ζ γ β O m Z layers)) J roles M L
    pr pa ready badArm badGlobal role ap arm global complete

open Filter

theorem image_arrays {I R B : Type*} [DecidableEq B] (H : Finset (R×B)) (F : Finset (Bit I B)) :
    (H.disjSum F).image physical=allInstalled H F := by
  ext Q
  simp only [allInstalled,mem_image,mem_disjSum,mem_union]
  constructor
  · rintro ⟨_,(⟨i,hi,rfl⟩|⟨i,hi,rfl⟩),eq⟩
    · exact Or.inl ⟨i,hi,eq⟩
    · exact Or.inr ⟨i,hi,eq⟩
  · rintro (⟨i,hi,eq⟩|⟨i,hi,eq⟩)
    · exact ⟨_,Or.inl ⟨i,hi,rfl⟩,eq⟩
    · exact ⟨_,Or.inr ⟨i,hi,rfl⟩,eq⟩

/-- The sampled-degree estimate on the nested physical law, uniform in the
preparation algorithm and its finite source sets. -/
theorem ordinary_sampled_degree (q r b M : ℕ) (rq : r<q) {C a : ℝ} (cp : 0≤C) (ap : 0≤a) :
    ∀ᶠ n : ℕ in atTop,∀ J : OrdinarySources q r n b,
      Bernoulli.expect J.roles (C/(n:ℝ)^(q-r)) (fun H =>
        Bernoulli.prob (J.experiment.unread M (listCount n) (fun _ => 0)) (((n:ℝ)^(q-r))⁻¹)
          (fun F => ∃e∈ordinary n r,(n:ℝ)^(1/3:ℝ)≤(degree (allInstalled H F) e:ℝ)))
        ≤(n:ℝ)^(-a) := by
  filter_upwards [Installation.ordinary_degrees b M r q rq cp ap] with n estimate
  intro J
  have cap := estimate J.experiment J.roles (univ : Finset (Fin b)) (by simp)
    (fun i hi => ⟨mem_univ _,J.legalRoles i hi⟩) J.legalArms
  simp only [VariableBernoulli.prob,Installation.sources,sourceRate,independent_arrays,image_arrays] at cap
  simpa only [Bernoulli.expect_indicator] using cap

/-- Failure of the final preparation costs at most the probability of failure
of the role service, the conditional history error, and the physical degree
tail. All three tests may depend on the actual installed sample. -/
theorem installationFailure_le_history (q r b M : ℕ) (rq : r<q) {C a : ℝ} (cp : 0≤C) (ap : 0≤a) :
    ∀ᶠ n : ℕ in atTop,∀ (J : OrdinarySources q r n b)
      (roleOK : Finset (Fin b×Finset (Fin n))→Prop)
      (done : Finset (Fin b×Finset (Fin n)) → Finset (Bit (Finset (Fin n)) (Finset (Fin n)))→Prop)
      {ζ γ β e₁ e₂ : ℝ} (O : Set (Finset (Fin n))) (m : Finset (Fin n)→ℕ) (Z : Finset (Finset (Fin n))),
    0≤e₂ →
    Bernoulli.prob J.roles (C/(n:ℝ)^(q-r)) (fun H => ¬roleOK H)≤e₁ →
    (∀H⊆J.roles,roleOK H → Bernoulli.prob (J.experiment.unread M (listCount n) (fun _ => 0))
      (((n:ℝ)^(q-r))⁻¹) (fun F => ¬done H F)≤e₂) →
    (∀H⊆J.roles,roleOK H → ∀ F⊆J.experiment.unread M (listCount n) (fun _ => 0),done H F →
      (∀ e∈ordinary n r,(degree (allInstalled H F) e:ℝ)≤(n:ℝ)^(1/3:ℝ)) →
      Nonempty (Installed q r n ζ γ β O m Z (allInstalled H F))) →
    installationFailure (q:=q) (r:=r) J.experiment J.roles M (listCount n) (C/(n:ℝ)^(q-r))
      (((n:ℝ)^(q-r))⁻¹) ζ γ β O m Z ≤e₁+e₂+(n:ℝ)^(-a) := by
  obtain ⟨N,hN⟩ := exists_nat_ge C
  filter_upwards [Installation.ordinary_degrees b M r q rq cp ap,eventually_ge_atTop (max N 1)] with n tail hn
  intro J roleOK done ζ γ β e₁ e₂ O m Z cost service history finish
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
  let badDegree (K : Finset ((Fin b×Finset (Fin n))⊕Bit (Finset (Fin n)) (Finset (Fin n)))) :=
    ∃e∈ordinary n r,(n:ℝ)^(1/3:ℝ)≤(degree (K.image physical) e:ℝ)
  apply preparation_events J.experiment J.roles M (listCount n) ⟨pp,pp'⟩ ⟨pr,pr'⟩ O m Z roleOK
    (fun H F => ¬done H F) badDegree service cost history
    (tail J.experiment J.roles (Finset.univ : Finset (Fin b)) (by simp)
      (fun i hi => ⟨Finset.mem_univ _,J.legalRoles i hi⟩) J.legalArms)
  intro H sub ok F legal success small
  apply finish H sub ok F legal (not_not.mp success)
  intro f face
  apply le_of_not_ge
  intro high
  apply small
  exact ⟨f,face,by rwa [image_arrays]⟩

end DesignThresholds.Precover
