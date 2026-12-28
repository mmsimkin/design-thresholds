module

public import DesignThresholds.PreparationEvents
public import DesignThresholds.SwitchMachine
public import DesignThresholds.RoleScale

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Fixed coordinates for the ordinary preparation. The role enumeration
and incidence pool precede both random draws, although the machine's state
and adaptive choices depend on the prepared role families. -/
noncomputable section
namespace DesignThresholds.Precover.OrdinarySources
open Finset Filter Switch Shared ArmLists
open scoped Classical

variable {n q r : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Zero A]
abbrev Face (n : ℕ) := Finset (Fin n)

def roleEquiv (sw : Switch.Pattern q r A) (n : ℕ) :
    Role sw × Face n ≃ Fin (Fintype.card (Role sw)) × Face n :=
  Equiv.prodCongr (Fintype.equivFin _) (Equiv.refl _)

def decoded (sw : Switch.Pattern q r A) (H : Finset (Fin (Fintype.card (Role sw)) × Face n)) :=
  H.map (roleEquiv sw n).symm.toEmbedding

/-- An inert descriptor of both source pools. After the role draw any actual
machine with this same incidence pool can be run on the arm coordinates. -/
def physical (sw : Switch.Pattern q r A) (host : Finset (Face n)) (rank : host⊆ordinary n q) :
    OrdinarySources q r n (Fintype.card (Role sw)) where
  Options := Unit
  States := Unit
  experiment := {
    faces := ordinary n r
    host := armHost q r n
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
    obtain ⟨fr,bq,sub⟩ := mem_armHost.mp hb
    exact ⟨mem_powersetCard.mpr ⟨sub,fr⟩,mem_ordinary.mpr bq⟩

theorem same_unread (sw : Switch.Pattern q r A) {host : Finset (Face n)} (rank : host⊆ordinary n q)
    {X S : Type*} (D : Installation (Face n) (Face n) X S) (pool : D.host=armHost q r n)
    (M L : ℕ) (u : Face n→ℕ) :
    (physical sw host rank).experiment.unread M L u=D.unread M L u := by
  ext ⟨l,i,k⟩
  simp only [Installation.mem_unread,pool,physical]

theorem decoded_map (sw : Switch.Pattern q r A) (H : Finset (Role sw × Face n)) :
    decoded sw (H.map (roleEquiv sw n).toEmbedding)=H := by
  ext i
  simp [decoded]

theorem role_law (sw : Switch.Pattern q r A) {host : Finset (Face n)} (rank : host⊆ordinary n q)
    (p : ℝ) (event : Finset (Role sw × Face n)→Prop) :
    Bernoulli.prob (physical sw host rank).roles p (fun H => event (decoded sw H)) =
      Bernoulli.prob (univ ×ˢ host) p event := by
  change Bernoulli.prob (((univ : Finset (Role sw)) ×ˢ host).map (roleEquiv sw n).toEmbedding) p (fun H => event (decoded sw H)) =_
  rw [Bernoulli.prob_map]
  simp only [decoded_map]

theorem sampled_roles (sw : Switch.Pattern q r A) (host Z : Finset (Face n)) (allow : Disjoint host Z)
    (H : Finset (Fin (Fintype.card (Role sw)) × Face n)) (F : Finset (Bit (Face n) (Face n))) (i : Role sw) :
    roleSample host (decoded sw H) i⊆allInstalled H F \ Z := by
  intro B hb
  simp only [roleSample,mem_filter] at hb
  obtain ⟨legal,hit⟩ := hb
  obtain ⟨t,ht,eq⟩ := mem_map.mp hit
  have same : t.2=B := congrArg Prod.snd eq
  exact mem_sdiff.mpr ⟨mem_union_left _ (mem_image.mpr ⟨t,ht,same⟩),disjoint_left.mp allow legal⟩

theorem sampled_arms {b : ℕ} (H : Finset (Fin b × Face n)) (F : Finset (Bit (Face n) (Face n))) (Z : Finset (Face n)) :
    F.image (fun z => z.2.1.2) \ Z ⊆allInstalled H F \ Z := by
  intro B h
  exact mem_sdiff.mpr ⟨mem_union_right _ (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩

/-- In positive rank a physical q-block is determined by its r-boundary. -/
theorem simple_boundaries {V : Type*} [DecidableEq V] (pool : Finset (Finset V))
    (hr : 0<r) (rq : r≤q) (rank : ∀ B∈pool,B.card=q) : Set.InjOn (powersetCard r) (pool:Set (Finset V)) := by
  intro B hB T hT eq
  have inc (U W : Finset V) (size : U.card=q) (sub : U.powersetCard r⊆W.powersetCard r) : U⊆W := by
    intro v hv
    obtain ⟨F,vF,Fu,sz⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hv)
      (by simpa only [card_singleton] using! hr) (rq.trans_eq size.symm)
    exact (mem_powersetCard.mp (sub (mem_powersetCard.mpr ⟨Fu,sz⟩))).1 (vF (mem_singleton_self _))
  exact Subset.antisymm (inc B T (rank B hB) (fun _ h => eq ▸ h)) (inc T B (rank T hT) (fun _ h => eq.symm ▸ h))

set_option maxHeartbeats 1200000 in
/-- Prepare the literal switch roles on the fixed ordinary source descriptor.
The codegree and all incidence hypotheses follow from the coloured physical
host; only its promised slot size, largest-class and near-regular degrees enter. -/
theorem physical_role_preparation (sw : Switch.Pattern q r A) (hr : 0<r) (rq : r<q) {ν : ℝ} (vp : 0<ν) :
    ∃ ω : ℝ,0<ω ∧ ∀ σ D₀ : ℝ,0<σ → 0<D₀ → ∃ C : ℝ,0<C ∧ ∀ a : ℝ,∀ᶠ n : ℕ in atTop,
    ∀ (full Z : Finset (Face n)) (x : Face n→Mask.Outcome (Mask.Palette q r)) (col : Mask.Palette q r),
      let vertices := Mask.vertices full x
      let U := Mask.slots full x col
      let host := Mask.ordinaryHost q r full Z x
      let J := physical sw host (filter_subset ..)
      let D := D₀*(n:ℝ)^(q-r)
      σ*(n:ℝ)^r≤U.card → (U.card:ℝ)≤(n:ℝ)^r → vertices.card≤(q.choose r)*U.card → U⊆vertices →
      (∀v∈vertices,(1-ω)*D≤(Greedy.through (powersetCard r) host v).card ∧
        ((Greedy.through (powersetCard r) host v).card:ℝ)≤D) →
      Bernoulli.prob J.roles (C/(n:ℝ)^(q-r)) (fun H =>
        ¬Nonempty (RoleDraw sw host (decoded sw H) U.card D ν (Pruning.serviceConstant (q.choose r))))≤(n:ℝ)^(-a) := by
  obtain ⟨ω,wp,prep⟩ := prepare_roles_power.{0,0,_} (univ : Finset (Role sw)) (q.choose r) r (q-r)
    (Nat.choose_pos rq.le) hr (Nat.sub_pos_of_lt rq) vp
  refine ⟨ω,wp,?_⟩
  intro σ D₀ sp dp
  obtain ⟨C,cp,law⟩ := prep σ D₀ sp dp
  refine ⟨C,cp,?_⟩
  intro a
  filter_upwards [law a] with n estimate
  intro full Z x col vertices U host J D lower upper cap slots degrees
  change Bernoulli.prob (physical sw host _).roles _ (fun H =>
    ¬Nonempty (RoleDraw sw host (decoded sw H) U.card D ν (Pruning.serviceConstant (q.choose r))))≤_
  rw [role_law sw (event:=fun H => ¬Nonempty (RoleDraw sw host H U.card D ν (Pruning.serviceConstant (q.choose r))))]
  have bound := estimate (powersetCard r) host vertices U lower upper (simple_boundaries host hr rq.le
    (fun _ hb => mem_ordinary.mp (mem_filter.mp hb).1)) cap slots
    (fun _ hb => (Mask.incidence full Z x col hb).1)
    (fun _ hb => (Mask.incidence full Z x col hb).2.1)
    (fun _ hb => (Mask.incidence full Z x col hb).2.2)
    (Mask.host_codegree rq full Z x) degrees
  convert bound using 1
  congr! 8

/-- The entire tagged sample projects into the physical q-block host. -/
theorem allInstalled_rank {b : ℕ} (J : OrdinarySources q r n b) (M L : ℕ)
    {H : Finset (Fin b×Face n)} {F : Finset (Bit (Face n) (Face n))}
    (roles : H⊆J.roles) (arms : F⊆J.experiment.unread M L (fun _ => 0)) :
    allInstalled H F⊆ordinary n q := by
  intro Q sampled
  rcases mem_union.mp sampled with used|used
  · obtain ⟨e,he,rfl⟩ := mem_image.mp used
    exact J.legalRoles e (roles he)
  · obtain ⟨⟨l,e,k⟩,he,rfl⟩ := mem_image.mp used
    exact (J.legalArms e (J.experiment.mem_unread.mp (arms he)).2.1).2

/-- A common service draw, uniformly controlled conditional arm histories,
and a verified terminal-state map suffice for the installation input. -/
theorem small_errors {a ε : ℝ} (ep : 0<ε) :
    ∀ᶠ n : ℕ in atTop,(n:ℝ)^(-(a+1))+(n:ℝ)^(-(a+1))+(n:ℝ)^(-(a+1))≤ε*(n:ℝ)^(-a) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (3/ε),eventually_ge_atTop (1:ℕ)] with n hn h1
  have pos : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have eq : (n:ℝ)^(-(a+1))=(n:ℝ)^(-a)/(n:ℝ) := by
    rw [show -(a+1)=-a+(-1) by ring,Real.rpow_add pos,Real.rpow_neg_one]; rfl
  rw [eq]
  have room := (div_le_iff₀ ep).mp hn
  apply (le_of_mul_le_mul_right (a:=(n:ℝ)) _ pos)
  field_simp
  linarith only [room]

end DesignThresholds.Precover.OrdinarySources
