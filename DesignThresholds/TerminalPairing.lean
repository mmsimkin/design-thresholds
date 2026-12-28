module

public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Sum
public import Mathlib.Tactic

@[expose] public section

/-! Pair the optional terminals and the two ends of each directed arc as
required by Appendix A. Hall's theorem gives the physical pairs directly. -/
noncomputable section
namespace DesignThresholds.PartiteBox
open Finset
open scoped Classical
variable {V S T A : Type*} [Fintype S] [Fintype T] [Fintype A]

/-- A perfect pairing of all signs. At a source or a head the negative
token pairs to a positive token at the same vertex, or the two tokens of
one unused arc pair across that arc. Parallel arcs have separate indices. -/
theorem pair_terminals (src : S→V) (snk : T→V) (tail head : A→V)
    (total : Fintype.card S=Fintype.card T)
    (cuts : ∀ W : Finset V,(univ.filter (fun i => src i∈W)).card ≤
      (univ.filter (fun j => snk j∈W)).card+(univ.filter (fun a => tail a∈W ∧ head a∉W)).card) :
    ∃ matchEnds : (S⊕A)≃(T⊕A),∀ i,
      Sum.elim src head i=Sum.elim snk tail (matchEnds i) ∨
        ∃ a : A,i=Sum.inr a ∧ matchEnds i=Sum.inr a := by
  let loc := Sum.elim src head
  let atR := Sum.elim snk tail
  let N (i : S⊕A) := (univ : Finset (T⊕A)).filter (fun j => loc i=atR j ∨ ∃ a:A,i=.inr a ∧ j=.inr a)
  have hall (X : Finset (S⊕A)) : X.card≤(X.biUnion N).card := by
    let W := X.image loc
    let srcW := univ.filter (fun s => src s∈W)
    let snkW := univ.filter (fun t => snk t∈W)
    let outgoing := univ.filter (fun a => tail a∈W)
    let inner := outgoing.filter (fun a => head a∈W)
    let extra := univ.filter (fun a => Sum.inr a∈X ∧ tail a∉W)
    have left : X⊆srcW.disjSum (inner∪extra) := by
      intro i mem
      have inside := mem_image_of_mem loc mem
      cases i with
      | inl s => exact inl_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,inside⟩)
      | inr a =>
        apply inr_mem_disjSum.mpr
        by_cases yes : tail a∈W
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,yes⟩,inside⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,mem,yes⟩)
    have sameV (j : T⊕A) (yes : atR j∈W) : j∈X.biUnion N := by
      obtain ⟨i,hi,eq⟩ := mem_image.mp yes
      exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,Or.inl eq⟩⟩
    have right : snkW.disjSum (outgoing∪extra)⊆X.biUnion N := by
      intro j hj
      cases j with
      | inl t => exact sameV _ (mem_filter.mp (inl_mem_disjSum.mp hj)).2
      | inr a =>
        rcases mem_union.mp (inr_mem_disjSum.mp hj) with out|trav
        · exact sameV _ (mem_filter.mp out).2
        · exact mem_biUnion.mpr ⟨.inr a,(mem_filter.mp trav).2.1,mem_filter.mpr ⟨mem_univ _,Or.inr ⟨a,rfl,rfl⟩⟩⟩
    have disj : Disjoint outgoing extra := disjoint_left.mpr (fun a ha hx =>
      (mem_filter.mp hx).2.2 (mem_filter.mp ha).2)
    have exitEq : outgoing.filter (fun a => head a∉W)=univ.filter (fun a => tail a∈W ∧ head a∉W) := by
      rw [filter_filter]
    have split := card_filter_add_card_filter_not (s:=outgoing) (fun a => head a∈W)
    change inner.card+_=outgoing.card at split
    rw [exitEq] at split
    have l := card_le_card left
    have r := card_le_card right
    rw [card_disjSum] at l r
    rw [card_union_of_disjoint disj] at r
    have union := card_union_le inner extra
    have cutCap := cuts W
    change srcW.card≤snkW.card+_ at cutCap
    omega
  obtain ⟨f,inj,works⟩ := (all_card_le_biUnion_card_iff_exists_injective N).mp hall
  have onto := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by simp [total]⟩
  exact ⟨Equiv.ofBijective f onto,fun i => (mem_filter.mp (works i)).2⟩

end DesignThresholds.PartiteBox
