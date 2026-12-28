module

public import DesignThresholds.PhysicalGroups

@[expose] public section

namespace DesignThresholds.Template.Copies
open Signed RefinedAbsorption RefinedAbsorption.Absorber17 Finset

/-- Uniformly bounded physical states for any named copy realization with
bounded ambient order. Each old subset belongs to a single original face. -/
theorem bounded_states_of_units (q r a : ℕ) (hr : 1≤r) (rq : r<q) :
    ∃ b : ℕ, ∀ {V M : Type} [DecidableEq V] [DecidableEq M] (U old : Finset V)
      (w : Weights V) (J : Finset (Finset V)) (p : V ↪ M) (d : UnitCopies U old q r w J p),
      d.ambient.card ≤ a → J⊆U.powersetCard r →
      (∀ f∈U.powersetCard r, project U q w f = indicator J f) →
      (∀ B∈U.powersetCard q, w B≠0 → ∃ e∈J, B∩old ⊆ e) →
      let incl := p.trans (Function.Embedding.inl : M ↪ ExtraVertices M)
      ∃ E Q₀ Q₁ : Finset (Finset (ExtraVertices M)),
        IsDecomposition q r E Q₀ ∧ IsDecomposition q r (gmap incl J ∪ E) Q₁ ∧
        E.card ≤ b ∧ Q₀.card ≤ b ∧ Q₁.card ≤ b ∧
        ∀ f∈E, ¬f⊆old.map incl ∧ ∃ e∈J, f ∩ old.map incl ⊆ e.map incl := by
  classical
  let width := 2^a
  obtain ⟨B,attached⟩ := rooted_states_of_groups q r width hr rq
  refine ⟨width + 2^width * B,?_⟩
  intro V M _ _ U old w J p d small rank fill legal
  let X := gmap p J
  let C := (occurrences U q w).biUnion (cell r)
  let R := C.biUnion d.atom
  obtain ⟨off,on,h⟩ := d.groups rank fill legal
  change RootGroups q r (old.map p) X R off on (X∪R).card at h
  have inAmbient : X∪R ⊆ d.ambient.powerset := by
    intro f hf
    apply mem_powerset.mpr
    rcases mem_union.mp hf with hx|hx
    · obtain ⟨e,he,rfl⟩ := mem_gmap.mp hx
      exact (map_subset_map.mpr (mem_powersetCard.mp (rank he)).1).trans d.ingredients
    · obtain ⟨t,ht,hf⟩ := mem_biUnion.mp hx
      exact (mem_powersetCard.mp (d.rank _ (mem_union_right _ ht) hf)).1
  have widthBound : (X∪R).card≤width :=
    (card_le_card inAmbient).trans ((card_powerset _).le.trans (Nat.pow_le_pow_right (by decide) small))
  have widened : RootGroups q r (old.map p) X R off on width :=
    {h with size := fun z hz => (h.size z hz).trans widthBound}
  have allSubs : off∪on ⊆ (X∪R).powerset := by
    intro z hz
    apply mem_powerset.mpr
    intro f hf
    rcases mem_union.mp hz with ho|ho
    · apply mem_union_right
      rw [←h.off_union]
      exact mem_biUnion.mpr ⟨z,ho,hf⟩
    · rw [←h.on_union]
      exact mem_biUnion.mpr ⟨z,ho,hf⟩
  have groupBound : (off∪on).card ≤ 2^width :=
    (card_le_card allSubs).trans ((card_powerset _).le.trans (Nat.pow_le_pow_right (by decide) widthBound))
  have rc : R.card≤width := (card_le_card (subset_union_right (s₁:=X) (s₂:=R))).trans widthBound
  obtain ⟨E,Q₀,Q₁,h₀,h₁,bs,b₀,b₁,geometry⟩ := attached M (old.map p) X R off on widened
  let i : M ↪ ExtraVertices M := Function.Embedding.inl
  have compose : gmap i X = gmap (p.trans i) J := by
    ext s
    simp only [X,mem_gmap]
    constructor
    · rintro ⟨_,⟨f,hf,rfl⟩,rfl⟩
      exact ⟨f,hf,(map_map ..).symm⟩
    · rintro ⟨f,hf,rfl⟩
      exact ⟨f.map p,⟨f,hf,rfl⟩,map_map ..⟩
  change IsDecomposition q r (gmap i X ∪ E) Q₁ at h₁
  rw [compose] at h₁
  have cost := Nat.mul_le_mul_right B groupBound
  refine ⟨E,Q₀,Q₁,h₀,h₁,bs.trans (Nat.add_le_add rc cost),b₀.trans (by omega),b₁.trans (by omega),?_⟩
  intro f hf
  obtain ⟨fresh,x,hx,sub⟩ := geometry f hf
  obtain ⟨e,he,rfl⟩ := mem_gmap.mp hx
  exact ⟨by simpa only [map_map] using fresh,e,he,by simpa only [map_map] using sub⟩

end DesignThresholds.Template.Copies
