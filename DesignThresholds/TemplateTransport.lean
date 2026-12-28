module

public import DesignThresholds.Shared.RoleAssembly

@[expose] public section

/-! Transport of an abstract template decomposition through current copy and absorber records
(§4). Abstract occurrence identifiers and physical block names are separate types. -/
namespace DesignThresholds.Template
open Shared
variable {I E F V : Type*} [DecidableEq I] [DecidableEq E] [DecidableEq F] [DecidableEq V]

def eligible (candidates : Finset I) (abstract : I → Finset F) (original live : Finset F) :=
  candidates.filter fun i => abstract i ∩ original ⊆ live

omit [DecidableEq I] in
/-- Each chosen occurrence stays eligible when its actual reserve faces survive. -/
theorem decomposition_survives (candidates chosen : Finset I) (abstract : I → Finset F)
    (original live extra L : Finset F) (subset : chosen ⊆ candidates) (kept : L ⊆ live)
    (separate : Disjoint extra original) (coverage : covered abstract chosen = extra ∪ L) :
    chosen ⊆ eligible candidates abstract original live := by
  intro i hi
  apply Finset.mem_filter.mpr ⟨subset hi,?_⟩
  intro f hf
  obtain ⟨ha,ho⟩ := Finset.mem_inter.mp hf
  have mem : f ∈ covered abstract chosen := Finset.mem_biUnion.mpr ⟨i,hi,ha⟩
  rw [coverage] at mem
  exact kept ((Finset.mem_union.mp mem).resolve_left (fun h => Finset.disjoint_left.mp separate h ho))

/-- Two fixed physical decompositions per current absorber and distinct simple copies. -/
structure PieceStates (live : Finset I) (abstract : I → Finset F) (bd : E → Finset V) where
  copy : F → Finset V
  additional : I → Finset V
  active : I → Finset E
  inactive : I → Finset E
  copy_disjoint : ∀ f g, f ≠ g → Disjoint (copy f) (copy g)
  extra_disjoint : ∀ i ∈ live, ∀ j ∈ live, i ≠ j → Disjoint (additional i) (additional j)
  extra_copy : ∀ i ∈ live, ∀ f, Disjoint (additional i) (copy f)
  active_match : ∀ i ∈ live, Matching bd (active i)
  inactive_match : ∀ i ∈ live, Matching bd (inactive i)
  active_cover : ∀ i ∈ live, covered bd (active i) = additional i ∪ (abstract i).biUnion copy
  inactive_cover : ∀ i ∈ live, covered bd (inactive i) = additional i

namespace PieceStates
variable {live : Finset I} {abstract : I → Finset F} {bd : E → Finset V} (z : PieceStates live abstract bd)

def blocks (chosen : Finset I) : Finset E :=
  live.biUnion fun i => if i ∈ chosen then z.active i else z.inactive i

omit [DecidableEq E] [DecidableEq F] in
private theorem state_coverage (chosen : Finset I) {i : I} (hi : i ∈ live) :
    covered bd (if i ∈ chosen then z.active i else z.inactive i) =
      z.additional i ∪ (if i ∈ chosen then (abstract i).biUnion z.copy else ∅) := by
  by_cases h : i ∈ chosen <;> simp [h,z.active_cover i hi,z.inactive_cover i hi]

/-- Inactive candidates may overlap on copy faces. Checking abstract matching only on
chosen candidates suffices for the union of active and inactive physical states. -/
theorem realize (chosen : Finset I) (sub : chosen ⊆ live) (compatible : Matching abstract chosen) :
    Matching bd (z.blocks chosen) ∧ covered bd (z.blocks chosen) =
      live.biUnion z.additional ∪ (covered abstract chosen).biUnion z.copy := by
  classical
  let state (i : I) := if i ∈ chosen then z.active i else z.inactive i
  have mem {i : I} (hi : i ∈ live) (v : V) : v ∈ covered bd (state i) ↔
      v ∈ z.additional i ∨ i ∈ chosen ∧ ∃ f ∈ abstract i, v ∈ z.copy f := by
    dsimp only [state]
    rw [z.state_coverage chosen hi]
    by_cases on : i ∈ chosen <;> simp [on]
  constructor
  · apply matching_biUnion bd live state
    · intro i hi
      dsimp only [state]
      split
      · exact z.active_match i hi
      · exact z.inactive_match i hi
    · intro i hi j hj ne
      apply Finset.disjoint_left.mpr
      intro v vi vj
      rcases (mem hi v).mp vi with li | ⟨ci,f,fi,vf⟩
      · rcases (mem hj v).mp vj with lj | ⟨_,g,_,vg⟩
        · exact Finset.disjoint_left.mp (z.extra_disjoint i hi j hj ne) li lj
        · exact Finset.disjoint_left.mp (z.extra_copy i hi g) li vg
      · rcases (mem hj v).mp vj with lj | ⟨cj,g,gj,vg⟩
        · exact Finset.disjoint_left.mp (z.extra_copy j hj f) lj vf
        · have eq : f = g := by
            by_contra hn
            exact Finset.disjoint_left.mp (z.copy_disjoint f g hn) vf vg
          exact ne (compatible ci cj fi (eq.symm ▸ gj))
  · ext v
    have hs : v ∈ covered bd (z.blocks chosen) ↔ ∃ i ∈ live, v ∈ covered bd (state i) := by
      simp only [blocks,state,mem_covered,Finset.mem_biUnion]
      constructor
      · rintro ⟨e,⟨i,hi,he⟩,hv⟩
        exact ⟨i,hi,e,he,hv⟩
      · rintro ⟨i,hi,e,he,hv⟩
        exact ⟨e,⟨i,hi,he⟩,hv⟩
    rw [hs]
    constructor
    · rintro ⟨i,hi,hv⟩
      rcases (mem hi v).mp hv with lv | ⟨on,f,fi,vf⟩
      · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,hi,lv⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨f,Finset.mem_biUnion.mpr ⟨i,on,fi⟩,vf⟩)
    · rintro hv
      rcases Finset.mem_union.mp hv with h | h
      · obtain ⟨i,hi,lv⟩ := Finset.mem_biUnion.mp h
        exact ⟨i,hi,(mem hi v).mpr (Or.inl lv)⟩
      · obtain ⟨f,hf,vf⟩ := Finset.mem_biUnion.mp h
        obtain ⟨i,on,fi⟩ := Finset.mem_biUnion.mp hf
        exact ⟨i,sub on,(mem (sub on) v).mpr (Or.inr ⟨on,f,fi,vf⟩)⟩

omit [DecidableEq F] in
/-- Every selected block belongs to one of the two fixed candidate lists. -/
theorem blocks_subset (chosen : Finset I) :
    z.blocks chosen ⊆ live.biUnion (fun i => z.active i ∪ z.inactive i) := by
  intro b hb
  obtain ⟨i,hi,hb⟩ := Finset.mem_biUnion.mp hb
  refine Finset.mem_biUnion.mpr ⟨i,hi,?_⟩
  by_cases h : i ∈ chosen
  · exact Finset.mem_union_left _ (by simpa [h] using hb)
  · exact Finset.mem_union_right _ (by simpa [h] using hb)

end PieceStates

/-- Conditional transport for a *whole family* of leftovers after a batch of deletions.
The two decompositions for each live piece and the physical extra family are fixed
before the leftover is given. All actual reserve faces use their unchanged singleton copy. -/
theorem transport_after_batch (candidates : Finset I) (abstract : I → Finset F)
    (original live extra : Finset F) (adm : Finset F → Prop) (bd : E → Finset F)
    (current : live ⊆ original) (separate : Disjoint extra original)
    (template : ∀ L ⊆ original, adm L → ∃ C ⊆ candidates, Matching abstract C ∧ covered abstract C = extra ∪ L)
    (z : PieceStates (eligible candidates abstract original live) abstract bd)
    (actual : ∀ f ∈ live, z.copy f = {f}) :
    let installed := eligible candidates abstract original live
    let additional := installed.biUnion z.additional ∪ extra.biUnion z.copy
    let blocks := installed.biUnion (fun i => z.active i ∪ z.inactive i)
    Disjoint additional live ∧ ∀ L ⊆ live, adm L →
      ∃ B ⊆ blocks, Matching bd B ∧ covered bd B = additional ∪ L := by
  classical
  intro installed additional blocks
  have singleton_image (L : Finset F) (hL : L ⊆ live) : L.biUnion z.copy = L := by
    ext f
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨g,hg,hf⟩
      rw [actual g (hL hg),Finset.mem_singleton] at hf
      exact hf ▸ hg
    · intro hf
      exact ⟨f,hf,by simp [actual f (hL hf)]⟩
  constructor
  · apply Finset.disjoint_left.mpr
    intro f ha hf
    have copy : f ∈ z.copy f := by simp [actual f hf]
    rcases Finset.mem_union.mp ha with inAbs | inCopy
    · obtain ⟨i,hi,h⟩ := Finset.mem_biUnion.mp inAbs
      exact Finset.disjoint_left.mp (z.extra_copy i hi f) h copy
    · obtain ⟨g,hg,h⟩ := Finset.mem_biUnion.mp inCopy
      have ne : g ≠ f := fun eq => Finset.disjoint_left.mp separate (eq ▸ hg) (current hf)
      exact Finset.disjoint_left.mp (z.copy_disjoint g f ne) h copy
  · intro L hL hadm
    obtain ⟨C,sub,matchC,cov⟩ := template L (hL.trans current) hadm
    have hi := decomposition_survives candidates C abstract original live extra L sub hL separate cov
    obtain ⟨matchB,covB⟩ := z.realize C hi matchC
    refine ⟨z.blocks C,z.blocks_subset C,matchB,?_⟩
    simpa [additional,installed,cov,Finset.union_biUnion,singleton_image L hL,Finset.union_assoc] using covB

end DesignThresholds.Template
