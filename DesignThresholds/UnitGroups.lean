module

public import DesignThresholds.CopyPartitions

@[expose] public section

/-! The two partitions of the unit occurrences of an integer filling. -/
namespace DesignThresholds.Template.Copies
open Signed Finset
variable {V : Type*} [DecidableEq V]

abbrev Occ (V : Type*) := Finset V × ℕ
abbrev UnitLabel (V : Type*) := Finset V × Option (Occ V)

/-- The tokens under a signed block occurrence. The genuine faces of the
original graph instead carry the option tag none. -/
def cell (r : ℕ) (o : Occ V) : Finset (UnitLabel V) :=
  (o.1.powersetCard r).image (fun f => (f,some o))

def genuine (J : Finset (Finset V)) : Finset (UnitLabel V) := J.image (fun f => (f,none))

def posSlots (units : Finset (Occ V)) (w : Weights V) (J : Finset (Finset V)) (f : Finset V) :=
  ((units.filter fun o => f ⊆ o.1 ∧ w o.1 < 0).image some) ∪ (if f∈J then {none} else ∅)

def negSlots (units : Finset (Occ V)) (w : Weights V) (f : Finset V) :=
  (units.filter fun o => f ⊆ o.1 ∧ 0 < w o.1).image some

def atFace (f : Finset V) (slots : Finset (Option (Occ V))) : Finset (UnitLabel V) :=
  slots.image (Prod.mk f)

@[simp] theorem mem_occurs (U : Finset V) (q : ℕ) (w : Weights V) (o : Occ V) :
    o∈occurrences U q w ↔ o.1∈U.powersetCard q ∧ o.2 < (w o.1).natAbs := by
  rcases o with ⟨t,i⟩
  simp [occurrences]

@[simp] theorem slot_mem (e f : Finset V) (k : Option (Occ V)) (s : Finset (Option (Occ V))) :
    (e,k) ∈ atFace f s ↔ e=f ∧ k∈s := by
  simp [atFace,eq_comm,and_comm]

@[simp] theorem mem_cell (f : Finset V) (k : Option (Occ V)) (r : ℕ) (o : Occ V) :
    (f,k)∈cell r o ↔ k=some o ∧ f∈o.1.powersetCard r := by
  simp [cell,eq_comm,and_comm]

theorem slots_separate (units : Finset (Occ V)) (w : Weights V) (J : Finset (Finset V)) (f : Finset V) :
    Disjoint (atFace f (posSlots units w J f)) (atFace f (negSlots units w f)) := by
  apply disjoint_left.mpr
  rintro ⟨e,k⟩ hp hn
  obtain ⟨_,pos⟩ := (slot_mem ..).mp hp
  obtain ⟨_,neg⟩ := (slot_mem ..).mp hn
  obtain ⟨o,ho,rfl⟩ := mem_image.mp neg
  have gt := (mem_filter.mp ho).2.2
  unfold posSlots at pos
  rcases mem_union.mp pos with pos|pos
  · obtain ⟨u,hu,eq⟩ := mem_image.mp pos
    cases Option.some.inj eq
    exact (lt_asymm gt) (mem_filter.mp hu).2.2
  · split_ifs at pos <;> simp at pos

theorem slots_equal (U : Finset V) (q : ℕ) (w : Weights V) (J : Finset (Finset V)) (f : Finset V)
    (row : project U q w f = indicator J f) :
    (atFace f (posSlots (occurrences U q w) w J f)).card =
      (atFace f (negSlots (occurrences U q w) w f)).card := by
  obtain ⟨eq⟩ := pair_at U q w J f row
  have h := Fintype.card_congr eq
  simp only [Fintype.card_coe] at h
  simpa [atFace,negSlots,posSlots,card_image_of_injective _ (Prod.mk_right_injective f),
    card_image_of_injective _ (Option.some_injective _)] using h

private theorem cell_partition (units : Finset (Occ V)) (r : ℕ) :
    Partition (units.image (cell r)) (units.biUnion (cell r)) := by
  constructor
  · intro a ha b hb ne
    obtain ⟨o,_,rfl⟩ := mem_image.mp ha
    obtain ⟨u,_,rfl⟩ := mem_image.mp hb
    apply disjoint_left.mpr
    rintro ⟨f,k⟩ ho hu
    exact ne (congrArg (cell r) (Option.some.inj (((mem_cell ..).mp ho).1.symm.trans ((mem_cell ..).mp hu).1)))
  · ext x
    simp

theorem all_unit_faces (U : Finset V) (q r : ℕ) (w : Weights V) (J : Finset (Finset V))
    (rank : J ⊆ U.powersetCard r) :
    (U.powersetCard r).biUnion (fun f =>
        atFace f (posSlots (occurrences U q w) w J f) ∪ atFace f (negSlots (occurrences U q w) w f)) =
      genuine J ∪ (occurrences U q w).biUnion (cell r) := by
  classical
  ext t
  rcases t with ⟨f,_|o⟩
  · simp [atFace,posSlots,negSlots,genuine,cell,mem_biUnion,mem_image,Prod.mk.injEq,mem_ite,
      and_left_comm,and_assoc,and_comm]
    exact ⟨fun h => h.2.2,fun h => ⟨(mem_powersetCard.mp (rank h)).2,(mem_powersetCard.mp (rank h)).1,h⟩⟩
  · have sub : ∀ o∈occurrences U q w, f⊆o.1 → f⊆U := fun u hu hf =>
      hf.trans ((mem_powersetCard.mp ((mem_occurs ..).mp hu).1).1)
    have nz (u) (hu : u∈occurrences U q w) : w u.1 ≠ 0 := by
      have pos := ((mem_occurs ..).mp hu).2
      intro zero
      simp [zero] at pos
    simp only [mem_biUnion,mem_union,slot_mem,mem_cell,Option.some.injEq,genuine,mem_image,
      Prod.mk.injEq,reduceCtorEq,and_false,exists_false,false_or]
    constructor
    · rintro ⟨e,he,⟨rfl,side⟩|⟨rfl,side⟩⟩
      · have hh : o∈occurrences U q w ∧ f⊆o.1 := by
          unfold posSlots at side
          rcases mem_union.mp side with h|h
          · obtain ⟨a,ha,eq⟩ := mem_image.mp h
            cases Option.some.inj eq
            exact ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.1⟩
          · split_ifs at h <;> simp at h
        exact ⟨o,hh.1,rfl,mem_powersetCard.mpr ⟨hh.2,(mem_powersetCard.mp he).2⟩⟩
      · obtain ⟨a,ha,eq⟩ := mem_image.mp side
        cases Option.some.inj eq
        exact ⟨_,(mem_filter.mp ha).1,rfl,mem_powersetCard.mpr ⟨(mem_filter.mp ha).2.1,(mem_powersetCard.mp he).2⟩⟩
    · rintro ⟨_,ho,rfl,hf⟩
      obtain ⟨fo,sz⟩ := mem_powersetCard.mp hf
      refine ⟨f,mem_powersetCard.mpr ⟨sub _ ho fo,sz⟩,?_⟩
      rcases lt_or_gt_of_ne (nz _ ho) with lt|gt
      · exact Or.inl ⟨rfl,mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨ho,fo,lt⟩))⟩
      · exact Or.inr ⟨rfl,mem_image_of_mem _ (mem_filter.mpr ⟨ho,fo,gt⟩)⟩


/-- The two partitions exist simultaneously for the specific integer filling.
Every first-mode group is the boundary of one labelled block occurrence.
Every second-mode group consists of exactly one positive and one negative
token for the same underlying face. -/
theorem unit_partitions (U : Finset V) (q r : ℕ) (w : Weights V) (J : Finset (Finset V))
    (rank : J ⊆ U.powersetCard r) (fill : ∀ f∈U.powersetCard r, project U q w f = indicator J f) :
    let units := occurrences U q w
    let copies := units.biUnion (cell r)
    Partition (units.image (cell r)) copies ∧
      ∃ pairs : Finset (Finset (UnitLabel V)), Partition pairs (genuine J ∪ copies) ∧
        ∀ part∈pairs, ∃ f∈U.powersetCard r, ∃ a∈posSlots units w J f, ∃ b∈negSlots units w f,
          part = {(f,a),(f,b)} := by
  classical
  let units := occurrences U q w
  let faces := U.powersetCard r
  let pos := fun f => atFace f (posSlots units w J f)
  let neg := fun f => atFace f (negSlots units w f)
  have pick (f : faces) := partition_pairs (pos f) (neg f) (slots_separate ..)
    (slots_equal U q w J f (fill f f.property))
  choose groups correct spec using pick
  have separate (i : faces) (_ : i ∈ faces.attach) (j : faces) (_ : j ∈ faces.attach) (ne : i ≠ j) :
      Disjoint (pos i ∪ neg i) (pos j ∪ neg j) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨e,k⟩ hi hj
    have key (f : faces) (h : (e,k)∈pos f ∪ neg f) : e=f.val := by
      rcases mem_union.mp h with p|n
      · exact ((slot_mem ..).mp p).1
      · exact ((slot_mem ..).mp n).1
    exact ne (Subtype.ext ((key i hi).symm.trans (key j hj)))
  have total := partition_union faces.attach (fun f => pos f ∪ neg f) groups separate (fun f _ => correct f)
  have union_eq : faces.attach.biUnion (fun f => pos f ∪ neg f) = faces.biUnion (fun f => pos f ∪ neg f) := by
    ext x
    simp
  rw [union_eq] at total
  have allEq := all_unit_faces U q r w J rank
  refine ⟨cell_partition units r,faces.attach.biUnion groups,allEq ▸ total,?_⟩
  intro g hg
  obtain ⟨f,_,gf⟩ := mem_biUnion.mp hg
  obtain ⟨p,hp,n,hn,eq⟩ := spec f g gf
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hn
  exact ⟨f,f.property,a,ha,b,hb,eq⟩

end DesignThresholds.Template.Copies
