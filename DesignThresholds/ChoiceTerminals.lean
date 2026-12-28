module

public import DesignThresholds.TemplateRouter

@[expose] public section

/-! Signed choices on list occurrences give equally many enabled terminals
on each underlying face. The vertex and partner sets are fixed before the
choice of leftover. -/
noncomputable section
namespace DesignThresholds.PartiteList.Choices
open Finset PartiteBox
open scoped Classical
variable {F T : Type} [Fintype T] (rows : T→Finset F) (X : Finset F)

abbrev Touch (f : F) := {t : T // f∈rows t}
abbrev Actual (f : F) := Fin (if f∈X then 1 else 0)
abbrev Right (f : F) := Touch rows f ⊕ Actual X f

def leftSet (P : Finset T) (f : F) : Finset (Touch rows f) := univ.filter (fun t => t.val∈P)

def rightSet (M : Finset T) (Y : Finset F) (f : F) : Finset (Right rows X f) :=
  (leftSet rows M f).disjSum (if f∈Y then univ else ∅)

theorem left_size (P : Finset T) (f : F) :
    (leftSet rows P f).card=(P.filter (fun t => f∈rows t)).card := by
  let g : Touch rows f↪T := Function.Embedding.subtype _
  have eq : (leftSet rows P f).map g=P.filter (fun t => f∈rows t) := by
    ext t
    constructor
    · intro ht;obtain ⟨u,hu,rfl⟩ := mem_map.mp ht
      exact mem_filter.mpr ⟨(mem_filter.mp hu).2,u.property⟩
    · intro ht;exact mem_map.mpr ⟨⟨t,(mem_filter.mp ht).2⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ht).1⟩,rfl⟩
  rw [←eq,card_map]

theorem right_size (M : Finset T) (Y : Finset F) (sub : Y⊆X) (f : F) :
    (rightSet rows X M Y f).card=(M.filter (fun t => f∈rows t)).card+if f∈Y then 1 else 0 := by
  rw [rightSet,card_disjSum,left_size]
  by_cases yes : f∈Y <;> simp [yes,Actual,show f∈Y → f∈X from fun h => sub h]

abbrev Network := (f : F)→Router (Touch rows f) (Right rows X f)

theorem network : ∃ G : Network rows X,
    (∀ f,Fintype.card (G f).Extra≤585*(2*(univ.filter (fun t => f∈rows t)).card+(if f∈X then 1 else 0))) ∧
    (∀ f a,(univ.filter ((G f).near a)).card≤119) ∧
    (∀ f b,(univ.filter (fun a => (G f).near a b)).card≤119) := by
  choose G count left right using fun f => router_for (Touch rows f) (Right rows X f)
  refine ⟨G,?_,left,right⟩
  intro f
  simpa [Right,Actual,Fintype.card_subtype,two_mul,add_assoc] using count f

theorem route_choices (G : Network rows X) (P M : Finset T) (Y : Finset F) (sub : Y⊆X)
    (counts : ∀ f,(P.filter (fun t => f∈rows t)).card=(M.filter (fun t => f∈rows t)).card+if f∈Y then 1 else 0) :
    ∀ f,∃ m : (↥(leftSet rows P f)⊕(G f).Extra)≃(↥(rightSet rows X M Y f)⊕(G f).Extra),
      ∀ a,(G f).near (includeTerminal (leftSet rows P f) a) (includeTerminal (rightSet rows X M Y f) (m a)) := by
  intro f
  exact (G f).route _ _ (by rw [left_size,right_size rows X M Y sub,counts f])

end DesignThresholds.PartiteList.Choices
