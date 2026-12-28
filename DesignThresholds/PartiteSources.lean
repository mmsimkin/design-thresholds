module

public import DesignThresholds.PartitePreparationEvents
public import DesignThresholds.PartiteArmTrial
public import DesignThresholds.PartiteRoleHost
public import DesignThresholds.RoleScale

@[expose] public section

/-! Fixed coordinates for the partite preparation. The role enumeration
and incidence pool precede both random draws, although the machine's state
and adaptive choices depend on the prepared role families. -/
noncomputable section
namespace DesignThresholds.Precover.Partite.Sources
open Finset Filter Switch Shared ArmLists
open scoped Classical

variable {n q r : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Zero A]

def roleEquiv (sw : Switch.Pattern q r A) (n : ℕ) :
    Role sw × Row q n ≃ Fin (Fintype.card (Role sw)) × Row q n :=
  Equiv.prodCongr (Fintype.equivFin _) (Equiv.refl _)

def decoded (sw : Switch.Pattern q r A) (H : Finset (Fin (Fintype.card (Role sw)) × Row q n)) :=
  H.map (roleEquiv sw n).symm.toEmbedding

/-- An inert descriptor of both source pools. After the role draw any actual
machine with this same incidence pool can be run on the arm coordinates. -/
def physical (sw : Switch.Pattern q r A) (host : Finset (Row q n)) (rank : host⊆partite q n q) :
    Sources q r n (Fintype.card (Role sw)) where
  Options := Unit
  States := Unit
  experiment := {
    faces := partite q n r
    host := Switch.Partite.armHost q r n
    roots := fun _ => ∅
    options := fun _ => ∅
    code := fun _ _ => ∅
    update := fun _ _ _ => () }
  roles := ((univ : Finset (Role sw)) ×ˢ host).map (roleEquiv sw n).toEmbedding
  legalRoles := by
    rintro _ hi
    obtain ⟨i,hI,rfl⟩ := mem_map.mp hi
    exact rank (mem_product.mp hI).2
  legalArms := by
    rintro ⟨f,B⟩ hb
    obtain ⟨fr,bq,sub⟩ := Switch.Partite.mem_armHost.mp hb
    exact ⟨mem_powersetCard.mpr ⟨sub,(mem_partite.mp fr).1⟩,bq⟩

theorem same_unread (sw : Switch.Pattern q r A) {host : Finset (Row q n)} (rank : host⊆partite q n q)
    {X S : Type*} (D : Installation (Row q n) (Row q n) X S) (pool : D.host=Switch.Partite.armHost q r n)
    (M L : ℕ) (u : Row q n→ℕ) :
    (physical sw host rank).experiment.unread M L u=D.unread M L u := by
  ext ⟨l,i,k⟩
  simp only [Installation.mem_unread,pool,physical]

theorem decoded_map (sw : Switch.Pattern q r A) (H : Finset (Role sw × Row q n)) :
    decoded sw (H.map (roleEquiv sw n).toEmbedding)=H := by
  ext i
  simp [decoded]

theorem role_law (sw : Switch.Pattern q r A) {host : Finset (Row q n)} (rank : host⊆partite q n q)
    (p : ℝ) (event : Finset (Role sw × Row q n)→Prop) :
    Bernoulli.prob (physical sw host rank).roles p (fun H => event (decoded sw H)) =
      Bernoulli.prob (univ ×ˢ host) p event := by
  change Bernoulli.prob (((univ : Finset (Role sw)) ×ˢ host).map (roleEquiv sw n).toEmbedding) p (fun H => event (decoded sw H)) =_
  rw [Bernoulli.prob_map]
  simp only [decoded_map]

theorem sampled_roles (sw : Switch.Pattern q r A) (host Z : Finset (Row q n)) (allow : Disjoint host Z)
    (H : Finset (Fin (Fintype.card (Role sw)) × Row q n)) (F : Finset (Bit (Row q n) (Row q n))) (i : Role sw) :
    roleSample host (decoded sw H) i⊆allInstalled H F \ Z := by
  intro B hb
  simp only [roleSample,mem_filter] at hb
  obtain ⟨legal,hit⟩ := hb
  obtain ⟨t,ht,eq⟩ := mem_map.mp hit
  have same : t.2=B := congrArg Prod.snd eq
  exact mem_sdiff.mpr ⟨mem_union_left _ (mem_image.mpr ⟨t,ht,same⟩),disjoint_left.mp allow legal⟩

theorem sampled_arms {b : ℕ} (H : Finset (Fin b × Row q n)) (F : Finset (Bit (Row q n) (Row q n))) (Z : Finset (Row q n)) :
    F.image (fun z => z.2.1.2) \ Z ⊆allInstalled H F \ Z := by
  intro B h
  exact mem_sdiff.mpr ⟨mem_union_right _ (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩

/-- Prepare the literal switch roles on the fixed partite source descriptor.
The codegree and all incidence hypotheses follow from the coloured physical
host; only its promised slot size, largest-class and near-regular degrees enter. -/
theorem physical_role_preparation (sw : Switch.Pattern q r A) (hr : 0<r) (rq : r<q) {ν : ℝ} (vp : 0<ν) :
    ∃ ω : ℝ,0<ω ∧ ∀ σ D₀ : ℝ,0<σ → 0<D₀ → ∃ C : ℝ,0<C ∧ ∀ a : ℝ,∀ᶠ n : ℕ in atTop,
    ∀ (full Z : Finset (Row q n)) (x : Row q n→Mask.Outcome (Mask.Palette q r)) (col : Mask.Palette q r),
      let vertices := Mask.Partite.vertices full x
      let U := Mask.Partite.slots full x col
      let host := Mask.Partite.host q r full Z x
      let J := physical sw host (filter_subset ..)
      let D := D₀*(n:ℝ)^(q-r)
      σ*(n:ℝ)^r≤U.card → (U.card:ℝ)≤(n:ℝ)^r → vertices.card≤(q.choose r)*U.card → U⊆vertices →
      (∀v∈vertices,(1-ω)*D≤(Greedy.through (powersetCard r) host v).card ∧
        ((Greedy.through (powersetCard r) host v).card:ℝ)≤D) →
      Bernoulli.prob J.roles (C/(n:ℝ)^(q-r)) (fun H =>
        ¬Nonempty (Prepared (univ : Finset (Role sw)) (powersetCard r) host (decoded sw H) U.card D ν (Pruning.serviceConstant (q.choose r))))≤(n:ℝ)^(-a) := by
  obtain ⟨ω,wp,choose⟩ := Mask.Partite.prepare_roles sw hr rq vp
  refine ⟨ω,wp,?_⟩
  intro σ D₀ sp dp
  obtain ⟨C,cp,law⟩ := choose σ D₀ sp dp
  refine ⟨C,cp,?_⟩
  intro a
  filter_upwards [law a] with n run
  intro full Z x col vertices U host J D lower upper cap slots degrees
  change Bernoulli.prob (physical sw host _).roles _ (fun H=>
    ¬Nonempty (Prepared (univ : Finset (Role sw)) (powersetCard r) host (decoded sw H) U.card D ν
      (Pruning.serviceConstant (q.choose r))))≤_
  refine (role_law sw (host:=host) (filter_subset ..) (C/(n:ℝ)^(q-r))
    (fun H=>¬Nonempty (Prepared (univ : Finset (Role sw)) (powersetCard r) host H U.card D ν
      (Pruning.serviceConstant (q.choose r))))).le.trans ?_
  exact run full Z x col lower upper cap slots degrees

/-- The entire tagged sample projects into the physical q-block host. -/
theorem allInstalled_rank {b : ℕ} (J : Sources q r n b) (M L : ℕ)
    {H : Finset (Fin b×Row q n)} {F : Finset (Bit (Row q n) (Row q n))}
    (roles : H⊆J.roles) (arms : F⊆J.experiment.unread M L (fun _ => 0)) :
    allInstalled H F⊆partite q n q := by
  intro Q sampled
  rcases mem_union.mp sampled with used|used
  · obtain ⟨e,he,rfl⟩ := mem_image.mp used
    exact J.legalRoles e (roles he)
  · obtain ⟨⟨l,e,k⟩,he,rfl⟩ := mem_image.mp used
    exact (J.legalArms e (J.experiment.mem_unread.mp (arms he)).2.1).2

end DesignThresholds.Precover.Partite.Sources
