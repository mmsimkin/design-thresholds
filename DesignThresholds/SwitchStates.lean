module

public import DesignThresholds.SwitchHistory
public import DesignThresholds.PlacedStates
public import RefinedAbsorption.Absorber17.Maps

@[expose] public section

/-! Indexed physical role and arm blocks in each state of a §6 switch. -/
noncomputable section
namespace DesignThresholds.Switch
open Finset Shared RefinedAbsorption
open scoped Classical
variable {q r n : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Zero A]

abbrev Arm (q r : ℕ) := {I : Finset (Fin q) // I.card=r}
abbrev Label (sw : Pattern q r A) := Role sw ⊕ Arm q r

def side {sw : Pattern q r A} (i : Role sw) : Bool := i.val.elim (fun _=>false) (fun _=>true)
def shape (sw : Pattern q r A) : Label sw → Finset (Fin q × A) := Sum.elim roleBlock sw.arm
def labels (sw : Pattern q r A) (on : Bool) := (univ : Finset (Label sw)).filter
  fun l => l.elim (fun i => side i=on) (fun _ => on=true)

theorem labels_image (sw : Pattern q r A) (on : Bool) :
    (labels sw on).image (shape sw) = if on then sw.active else sw.inactive := by
  ext B
  constructor
  · intro hb
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hb
    rcases l with ⟨B,h⟩|j
    · have selected := (mem_filter.mp hl).2
      cases B with
      | inl B =>
        change false=on at selected
        subst on
        exact inl_mem_disjSum.mp h
      | inr B =>
        change true=on at selected
        subst on
        exact (mem_filter.mp (inr_mem_disjSum.mp h)).1
    · have selected := (mem_filter.mp hl).2
      change on=true at selected
      subst on
      exact sw.arm_mem j
  · intro h
    cases on with
    | false =>
      let i : Role sw := ⟨.inl B,inl_mem_disjSum.mpr h⟩
      exact mem_image.mpr ⟨.inl i,by simp [labels,side,i],rfl⟩
    | true =>
      by_cases arm : ∃ I,B=sw.arm I
      · obtain ⟨I,rfl⟩ := arm
        exact mem_image.mpr ⟨.inr I,by simp [labels],rfl⟩
      · let i : Role sw := ⟨.inr B,inr_mem_disjSum.mpr (mem_filter.mpr ⟨h,fun I eq => arm ⟨I,eq⟩⟩)⟩
        exact mem_image.mpr ⟨.inl i,by simp [labels,side,i],rfl⟩

theorem labels_injective (sw : Pattern q r A) (on : Bool) : Set.InjOn (shape sw) (labels sw on) := by
  rintro (⟨i,hi⟩|i) a (⟨j,hj⟩|j) b eq
  · apply congrArg Sum.inl
    apply Subtype.ext
    cases i with
    | inl l => cases j with
      | inl k => exact congrArg Sum.inl eq
      | inr k => cases on <;> simp_all [labels,side]
    | inr l => cases j with
      | inl k => cases on <;> simp_all [labels,side]
      | inr k => exact congrArg Sum.inr eq
  · cases i with
    | inl l => cases on <;> simp_all [labels,side]
    | inr l => exact False.elim ((mem_filter.mp (inr_mem_disjSum.mp hi)).2 j eq)
  · cases j with
    | inl k => cases on <;> simp_all [labels,side]
    | inr k => exact False.elim ((mem_filter.mp (inr_mem_disjSum.mp hj)).2 i eq.symm)
  · exact congrArg Sum.inr (sw.arm_injective eq)

variable {V : Type} [DecidableEq V]

def Visit.emb (u : Visit q A n V) : Fin q×A ↪ V := ⟨place u.g u.f,u.injective⟩
def Visit.rootFaces (u : Visit q A n V) (r : ℕ) := (univ.map u.g).powersetCard r
def Visit.row (u : Visit q A n V) (sw : Pattern q r A) (l : Label sw) := (shape sw l).map u.emb

theorem Visit.row_role (u : Visit q A n V) (sw : Pattern q r A) (i : Role sw) :
    u.row sw (.inl i)=u.block i := map_eq_image u.emb _

omit [Fintype A] [DecidableEq V] in
private theorem Visit.root_map (u : Visit q A n V) : (root q A).map u.emb=univ.map u.g := by
  ext v
  constructor
  · intro h
    obtain ⟨⟨i,a⟩,hi,rfl⟩ := mem_map.mp h
    have z := (mem_graph.mp hi).2
    change 0=a at z
    subst a
    exact mem_map.mpr ⟨i,mem_univ _,by simp [emb]⟩
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_map.mp h
    exact mem_map.mpr ⟨(i,0),by simp [root],by simp [emb]⟩

private theorem state_decomp (sw : Pattern q r A) (on : Bool) :
    IsDecomposition q r (freshFaces q r A ∪ (if on then (root q A).powersetCard r else ∅))
      (if on then sw.active else sw.inactive) := by
  refine ⟨?_,?_,?_⟩
  · intro f hf
    rcases mem_union.mp hf with h|h
    · exact (mem_freshFaces.mp h).1.1
    · cases on with
      | true => exact (mem_powersetCard.mp h).2
      | false => exact (notMem_empty _ h).elim
  · intro B hb
    have member : B∈sw.inactive∪sw.active := by cases on <;> simp_all
    obtain ⟨w,rfl⟩ := sw.blocks _ member
    simp
  · intro f size
    cases on with
    | false => simpa using! sw.inactive_degree f size
    | true => simpa [size] using! sw.active_degree f size

theorem Visit.state (u : Visit q A n V) (sw : Pattern q r A) (on : Bool) :
    Matching (fun l => (u.row sw l).powersetCard r) (labels sw on) ∧
      covered (fun l => (u.row sw l).powersetCard r) (labels sw on) =
        u.faces r ∪ (if on then u.rootFaces r else ∅) := by
  have geom := Template.decomp_matching ((state_decomp sw on).gmap u.emb)
  have image : (labels sw on).image (u.row sw)=gmap u.emb (if on then sw.active else sw.inactive) := by
    rw [← labels_image, gmap,map_eq_image,image_image]; rfl
  have right : gmap u.emb (freshFaces q r A ∪ (if on then (root q A).powersetCard r else ∅))
      = u.faces r ∪ (if on then u.rootFaces r else ∅) := by
    rw [gmap_union]
    have w : gmap u.emb (freshFaces q r A)=u.faces r := by
      rw [gmap,map_eq_image,Visit.faces]
      exact image_congr (fun e _ => map_eq_image u.emb e)
    rw [w]
    cases on with
    | false => simp [gmap]
    | true => simp only [ite_true]; exact congrArg (u.faces r ∪ ·) ((gmap_cliqueEdges u.emb r _).trans (congrArg (powersetCard r) u.root_map))
  have lift (i) (hi:i∈labels sw on) : u.row sw i∈gmap u.emb (if on then sw.active else sw.inactive) :=
    image ▸ mem_image_of_mem _ hi
  refine ⟨fun _ hi _ hj _ hf ht => labels_injective sw on hi hj (map_injective u.emb (geom.1 (lift _ hi) (lift _ hj) hf ht)),?_⟩
  rw [←right,←geom.2,←image]
  ext f
  simp only [mem_covered,mem_image]
  constructor
  · rintro ⟨l,hl,hf⟩; exact ⟨_,⟨l,hl,rfl⟩,hf⟩
  · rintro ⟨_,⟨l,hl,rfl⟩,hf⟩; exact ⟨l,hl,hf⟩

end DesignThresholds.Switch
