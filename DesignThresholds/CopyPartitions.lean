module

public import DesignThresholds.CopyPairing

@[expose] public section

namespace DesignThresholds.Template.Copies
open Finset
variable {I A B : Type*} [DecidableEq I] [DecidableEq A] [DecidableEq B]

/-- Finite partitions of labelled copies, with the covered family recorded. -/
structure Partition (parts : Finset (Finset A)) (total : Finset A) : Prop where
  disjoint : (parts : Set (Finset A)).PairwiseDisjoint id
  cover : parts.biUnion id = total

theorem Partition.inside {parts : Finset (Finset A)} {total : Finset A} (p : Partition parts total)
    {w : Finset A} (hw : w ∈ parts) : w ⊆ total := by
  intro x hx
  rw [←p.cover]
  exact mem_biUnion.mpr ⟨w,hw,hx⟩

/-- A pair of equally large, disjoint collections partitions into opposite
pairs. The elements need not have any given ordering. -/
theorem partition_pairs (pos neg : Finset A) (sep : Disjoint pos neg) (eq : pos.card = neg.card) :
    ∃ pairs : Finset (Finset A), Partition pairs (pos ∪ neg) ∧
      ∀ w∈pairs, ∃ p∈pos, ∃ n∈neg, w = {p,n} := by
  classical
  let partner := Finset.equivOfCardEq eq
  let pack (p : pos) : Finset A := {p.val,(partner p).val}
  let pairs := pos.attach.image pack
  refine ⟨pairs,⟨?_,?_⟩,?_⟩
  · intro a ha b hb ne
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    obtain ⟨y,_,rfl⟩ := mem_image.mp hb
    apply disjoint_left.mpr
    intro v h1 h2
    change v∈pack x at h1
    change v∈pack y at h2
    simp only [pack,mem_insert,mem_singleton] at h1 h2
    rcases h1 with h|h <;> rcases h2 with k|k
    · exact ne (congrArg pack (Subtype.ext (h.symm.trans k)))
    · exact disjoint_left.mp sep (h.symm ▸ x.property) (k.symm ▸ (partner y).property)
    · exact disjoint_left.mp sep (k.symm ▸ y.property) (h.symm ▸ (partner x).property)
    · exact ne (congrArg pack (partner.injective (Subtype.ext (h.symm.trans k))))
  · ext v
    constructor
    · intro hv
      obtain ⟨_,hp,hv⟩ := mem_biUnion.mp hv
      obtain ⟨p,_,rfl⟩ := mem_image.mp hp
      change v∈pack p at hv
      rcases mem_insert.mp hv with rfl|h
      · exact mem_union_left _ p.property
      · exact mem_union_right _ ((mem_singleton.mp h).symm ▸ (partner p).property)
    · intro hv
      rcases mem_union.mp hv with hp|hn
      · let a : pos := ⟨v,hp⟩
        exact mem_biUnion.mpr ⟨pack a,mem_image_of_mem _ (mem_attach ..),mem_insert_self ..⟩
      · obtain ⟨a,ha⟩ := partner.surjective ⟨v,hn⟩
        exact mem_biUnion.mpr ⟨pack a,mem_image_of_mem _ (mem_attach ..),mem_insert_of_mem
          (mem_singleton.mpr (congrArg Subtype.val ha).symm)⟩
  · intro w hw
    obtain ⟨p,_,rfl⟩ := mem_image.mp hw
    exact ⟨p,p.property,partner p,(partner p).property,rfl⟩

/-- Replace distinct tokens by pairwise disjoint physical face sets. Empty
images are permitted. The resulting nonempty pieces retain a unique source. -/
theorem Partition.realize {parts : Finset (Finset A)} {total : Finset A} (partition : Partition parts total)
    (copy : A → Finset B) (sep : ∀ a∈total, ∀ b∈total, a≠b → Disjoint (copy a) (copy b)) :
    Partition (parts.image (fun w => w.biUnion copy)) (total.biUnion copy) := by
  classical
  constructor
  · intro x hx y hy ne
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    apply disjoint_left.mpr
    intro f fu fv
    obtain ⟨a,au,fa⟩ := mem_biUnion.mp fu
    obtain ⟨b,bv,fb⟩ := mem_biUnion.mp fv
    by_cases ab : a=b
    · exact disjoint_left.mp (partition.disjoint hu hv (fun h => ne (congrArg (fun w : Finset A => w.biUnion copy) h))) au (ab ▸ bv)
    · exact disjoint_left.mp (sep _ (partition.inside hu au) _ (partition.inside hv bv) ab) fa fb
  · rw [←partition.cover]
    ext f
    simp only [mem_biUnion,mem_image,id_eq]
    constructor
    · rintro ⟨_,⟨w,hw,rfl⟩,hf⟩
      obtain ⟨a,ha,af⟩ := mem_biUnion.mp hf
      exact ⟨a,⟨w,hw,ha⟩,af⟩
    · rintro ⟨a,⟨w,hw,ha⟩,af⟩
      exact ⟨w.biUnion copy,⟨w,hw,rfl⟩,mem_biUnion.mpr ⟨a,ha,af⟩⟩

/-- Combine partitions belonging to different underlying faces or block
occurrences. The same statement covers singleton and empty fibers. -/
theorem partition_union (index : Finset I) (fiber : I → Finset A) (parts : I → Finset (Finset A))
    (apart : ∀ i∈index, ∀ j∈index, i≠j → Disjoint (fiber i) (fiber j))
    (localParts : ∀ i∈index, Partition (parts i) (fiber i)) :
    Partition (index.biUnion parts) (index.biUnion fiber) := by
  classical
  constructor
  · intro w hw u hu ne
    obtain ⟨i,hi,wi⟩ := mem_biUnion.mp hw
    obtain ⟨j,hj,uj⟩ := mem_biUnion.mp hu
    by_cases eq : i=j
    · exact (localParts i hi).disjoint wi (eq ▸ uj) ne
    · exact (apart i hi j hj eq).mono ((localParts i hi).inside wi) ((localParts j hj).inside uj)
  · ext x
    constructor
    · intro hx
      obtain ⟨w,hw,xw⟩ := mem_biUnion.mp hx
      obtain ⟨i,hi,wi⟩ := mem_biUnion.mp hw
      exact mem_biUnion.mpr ⟨i,hi,(localParts i hi).inside wi xw⟩
    · intro hx
      obtain ⟨i,hi,xi⟩ := mem_biUnion.mp hx
      rw [←(localParts i hi).cover] at xi
      obtain ⟨w,wi,xw⟩ := mem_biUnion.mp xi
      exact mem_biUnion.mpr ⟨w,mem_biUnion.mpr ⟨i,hi,wi⟩,xw⟩

end DesignThresholds.Template.Copies
