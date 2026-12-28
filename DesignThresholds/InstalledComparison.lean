module

public import DesignThresholds.PreparedInput
public import DesignThresholds.UpperSampleBudget

@[expose] public section

/-! Removing the four physical tags in the ordinary preparation-to-threshold
reduction. -/
noncomputable section
open scoped Classical
open Filter
namespace DesignThresholds.Precover
open Finset ArmLists
variable {n q r lam : ℕ}

private theorem image_disjSum_eq {I J B : Type*} [DecidableEq B]
    (X : Finset I) (Y : Finset J) (a : I→B) (b : J→B) :
    (X.disjSum Y).image (Sum.elim a b)=X.image a∪Y.image b := by
  ext t
  simp only [mem_image,mem_union,mem_disjSum]
  constructor
  · rintro ⟨e,(⟨k,h,rfl⟩|⟨k,h,rfl⟩),eq⟩
    · exact Or.inl ⟨k,h,eq⟩
    · exact Or.inr ⟨k,h,eq⟩
  · rintro (⟨k,h,eq⟩|⟨k,h,eq⟩)
    · exact ⟨_,Or.inl ⟨k,h,rfl⟩,eq⟩
    · exact ⟨_,Or.inr ⟨k,h,rfl⟩,eq⟩

/-- All sampled role blocks and arms, whether inspected or not. -/
def allInstalled {R I B : Type*} [DecidableEq B] (roles : Finset (R×B)) (arms : Finset (Bit I B)) :=
  roles.image Prod.snd∪arms.image (fun e => e.2.1.2)

theorem image_all {R I B : Type*} [DecidableEq B] (H : Finset (R×B)) (F : Finset (Bit I B))
    (M A : Finset B) :
    ((H.disjSum F).disjSum (M.disjSum A)).image Installation.allPhysical=M∪A∪allInstalled H F := by
  rw [Installation.allPhysical,image_disjSum_eq,physical,image_disjSum_eq,image_disjSum_eq]
  simp [allInstalled,union_comm]

/-- The probability that the two preliminary sampled arrays have no valid
installed physical configuration. The actual tagged products and pool
multiplicities remain visible. -/
def installationFailure {I R X S : Type*} [DecidableEq I] [DecidableEq R]
    (J : Installation I (Finset (Fin n)) X S) (roles : Finset (R×Finset (Fin n))) (M L : ℕ)
    (pRole pArm ζ γ β : ℝ) (O : Set (Finset (Fin n))) (m : Finset (Fin n)→ℕ) (Z : Finset (Finset (Fin n))) :=
  Bernoulli.expect roles pRole (fun H => Bernoulli.prob (J.unread M L (fun _ => 0)) pArm
    (fun F => ¬Nonempty (Installed q r n ζ γ β O m Z (allInstalled H F))))

/-- Four independent tagged samples on an arbitrary finite physical block
host, followed by a monotone success event. A good installation is tested
before either of the final two arrays is exposed. -/
theorem installed_comparison_on {I R X S B : Type*} [DecidableEq I] [DecidableEq R] [DecidableEq B]
    (blocks : Finset B) (event : Finset B→Prop) (prepared : Finset B→Prop)
    (monotone : ∀H K,H⊆K → event H → event K)
    (J : Installation I B X S) (roles : Finset (R×B)) (ids : Finset R)
    (bd : B→Finset I) (M L d : ℕ) {pRole pArm pMain pAux p e₁ e₂ : ℝ}
    (pr : 0≤pRole ∧ pRole≤1) (pa : 0≤pArm ∧ pArm≤1) (pm : 0≤pMain ∧ pMain≤1)
    (px : 0≤pAux ∧ pAux≤1) (top : p≤1)
    (roleIn : ∀ i∈roles,i.1∈ids ∧ i.2∈blocks)
    (armIn : ∀ i∈J.host,i.1∈bd i.2 ∧ i.2∈blocks) (width : ∀ t∈blocks,(bd t).card≤d)
    (budget : pMain+ids.card*pRole+d*M*L*pArm+pAux≤p)
    (prep : Bernoulli.expect roles pRole (fun H=>Bernoulli.prob (J.unread M L (fun _=>0)) pArm
      (fun F=> ¬prepared (allInstalled H F)))≤e₁)
    (eb : 0≤e₂)
    (finish : ∀layers,prepared layers → Bernoulli.expect blocks pMain (fun K=>Bernoulli.prob blocks pAux
      (fun A=> ¬event (K∪A∪layers)))≤e₂) : 1-(e₁+e₂) ≤ Bernoulli.prob blocks p event := by
  classical
  let law := J.unread M L (fun _ => 0)
  have cmp := J.physical_comparison roles ids blocks bd M L d pr pa pm px top roleIn armIn width budget event monotone
  apply le_trans _ cmp
  unfold VariableBernoulli.prob
  rw [J.independent_sources]
  let primary (H : Finset (R×B)) (F : Finset (Bit I B)) := Bernoulli.expect blocks pMain (fun K=>Bernoulli.prob blocks pAux (fun A=> ¬event (K∪A∪allInstalled H F)))
  have identity (H : Finset (R×B)) (F : Finset (Bit I B)) :
      Bernoulli.expect blocks pMain (fun K => Bernoulli.expect blocks pAux (fun A =>
        if event (((H.disjSum F).disjSum (K.disjSum A)).image Installation.allPhysical) then 1 else 0)) =
      1-primary H F := by
    simp only [image_all]
    have inner (K) : Bernoulli.expect blocks pAux (fun A => if event (K∪A∪allInstalled H F) then 1 else 0) =
        1-Bernoulli.prob blocks pAux (fun A => ¬ event (K∪A∪allInstalled H F)) := by
      rw [Bernoulli.expect_indicator,Bernoulli.prob_not]
      ring
    simp_rw [inner]
    rw [Bernoulli.expect_sub,Bernoulli.expect_const]
  simp_rw [identity]
  simp_rw [Bernoulli.expect_sub,Bernoulli.expect_const]
  apply sub_le_sub_left _ 1
  have per (H : Finset (R×B)) (F : Finset (Bit I B)) :
      primary H F≤(if ¬prepared (allInstalled H F) then 1 else 0)+e₂ := by
    by_cases ok : prepared (allInstalled H F)
    · rw [ite_eq_right (not_not_intro ok),zero_add]
      exact finish _ ok
    · rw [ite_eq_left ok]
      apply le_trans _ (le_add_of_nonneg_right eb)
      change Bernoulli.expect blocks pMain _≤1
      rw [←Bernoulli.expect_const blocks pMain 1]
      exact Bernoulli.expect_mono _ pm.1 pm.2 (fun _ _ =>
        (Bernoulli.prob_mono_event px.1 px.2 (B:=fun _ => True) (fun _ _ _ => trivial)).trans_eq
          (Bernoulli.prob_true blocks pAux))
  apply (Bernoulli.expect_mono _ pr.1 pr.2 (fun H _ => Bernoulli.expect_mono law pa.1 pa.2 (fun F _ => per H F))).trans
  simp_rw [Bernoulli.expect_add,Bernoulli.expect_const,Bernoulli.expect_indicator]
  exact add_le_add prep le_rfl

theorem installed_comparison {I R X S : Type*} [DecidableEq I] [DecidableEq R]
    (J : Installation I (Finset (Fin n)) X S) (roles : Finset (R×Finset (Fin n))) (ids : Finset R)
    (bd : Finset (Fin n)→Finset I) (M L d : ℕ) {pRole pArm pMain pAux p ζ γ β e₁ e₂ : ℝ}
    (pr : 0≤pRole ∧ pRole≤1) (pa : 0≤pArm ∧ pArm≤1) (pm : 0≤pMain ∧ pMain≤1)
    (px : 0≤pAux ∧ pAux≤1) (top : p≤1)
    (roleIn : ∀ i∈roles,i.1∈ids ∧ i.2∈ordinary n q)
    (armIn : ∀ i∈J.host,i.1∈bd i.2 ∧ i.2∈ordinary n q) (width : ∀ t∈ordinary n q,(bd t).card≤d)
    (budget : pMain+ids.card*pRole+d*M*L*pArm+pAux≤p)
    (O : Set (Finset (Fin n))) (m : Finset (Fin n)→ℕ) (Z : Finset (Finset (Fin n)))
    (prep : installationFailure (q:=q) (r:=r) J roles M L pRole pArm ζ γ β O m Z≤e₁)
    (eb : 0≤e₂)
    (finish : ∀ layers,Nonempty (Installed q r n ζ γ β O m Z layers) → finalFailure q r m Z layers pMain pAux≤e₂) :
    1-(e₁+e₂) ≤ Bernoulli.prob (ordinary n q) p (Robust.Decomposes (ordinary n r) Z m) := by
  apply installed_comparison_on (ordinary n q) (Robust.Decomposes (ordinary n r) Z m)
    (fun B=>Nonempty (Installed q r n ζ γ β O m Z B)) _ J roles ids bd M L d pr pa pm px top
    roleIn armIn width budget prep eb finish
  intro H K sub ok
  obtain ⟨Y,part,cov⟩ := ok
  exact ⟨Y,fun _ ht => mem_sdiff.mpr ⟨sub (mem_sdiff.mp (part ht)).1,(mem_sdiff.mp (part ht)).2⟩,cov⟩

end DesignThresholds.Precover
