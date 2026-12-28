module

public import DesignThresholds.PartiteAntiClique

@[expose] public section

/-! Transport the part labels through the full multi-absorber conversion.
The construction of the underlying two decompositions is due to the
vendored RefinedAbsorption library. -/
noncomputable section
namespace DesignThresholds.PartiteAbsorber
open Finset RefinedAbsorption RefinedAbsorption.Absorber17
open scoped Classical
variable {q r : ℕ} {V : Type} [DecidableEq V] {J : Finset (Finset V)}
variable (D : MultiData q r V J) (Z : Gadget q r) (part : V→Fin q)

abbrev gluedPart : VT D Z.toACAbsorber→Fin q :=
  Sum.elim part (Sum.elim (fun y => jf q r (y.1.image part) y.2.2) (fun y => Z.part y.2))

variable (ordered : ∀ t k,part (emb D t k)=k)

include ordered in
private theorem type_image (I : Finset (Fin q)) (t) : (I.map (emb D t)).image part=I := by
  ext k
  simp [ordered]

include ordered in
theorem glued_part (t) (x : Z.T) : gluedPart D Z part (gE D Z.toACAbsorber t x)=Z.part x := by
  rcases ac_kind Z.toACAbsorber x with ⟨i,rfl⟩ | ⟨I,hI,s,rfl⟩ | ⟨hx,hy⟩
  · rw [gE,Function.Embedding.coeFn_mk,gf_rv]
    exact (ordered t i).trans (Z.root_part i).symm
  · rw [gE,Function.Embedding.coeFn_mk,gf_yv _ _ _ hI,Z.private_part]
    change jf q r ((I.map (emb D t)).image part) s=jf q r I s
    rw [type_image D part ordered]
  · rw [gE,Function.Embedding.coeFn_mk,gf_fresh _ _ _ hx hy]
    rfl

theorem anti_faces (e : Finset Z.T) (he : e∈ACg Z.toACAbsorber) : Rainbow Z.part e := by
  obtain ⟨I,hI,hh⟩ := mem_biUnion.mp he
  have sub := (mem_powersetCard.mp (mem_sdiff.mp hh).1).1
  intro x hx y hy eq
  rcases mem_union.mp (sub hx) with root | priv <;> rcases mem_union.mp (sub hy) with root' | priv'
  · obtain ⟨i,_,rfl⟩ := mem_map.mp root
    obtain ⟨j,_,rfl⟩ := mem_map.mp root'
    rw [Z.root_part,Z.root_part] at eq
    rw [eq]
  · obtain ⟨i,hi,rfl⟩ := mem_map.mp root
    obtain ⟨s,_,rfl⟩ := mem_image.mp priv'
    rw [Z.root_part,Z.private_part] at eq
    exact (jf_notMem hI s (eq ▸ hi)).elim
  · obtain ⟨j,hj,rfl⟩ := mem_map.mp root'
    obtain ⟨s,_,rfl⟩ := mem_image.mp priv
    rw [Z.private_part,Z.root_part] at eq
    exact (jf_notMem hI s (eq.symm ▸ hj)).elim
  · obtain ⟨s,_,rfl⟩ := mem_image.mp priv
    obtain ⟨v,_,rfl⟩ := mem_image.mp priv'
    rw [Z.private_part,Z.private_part] at eq
    rw [jf_injective hI eq]

/-- Every added face belongs to the image of a single source occurrence,
including the anti-edges identified between opposite occurrences. -/
theorem face_source (e : Finset (VT D Z.toACAbsorber)) (he : e∈Abs D Z.toACAbsorber) :
    ∃ t f, f∈Z.Rest ∪ ACg Z.toACAbsorber ∧ f.map (gE D Z.toACAbsorber t)=e := by
  rcases mem_union.mp he with both | anti
  · rcases mem_union.mp both with h | h
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
      obtain ⟨f,hf,eq⟩ := mem_gmap.mp hi
      exact ⟨.inl i,f,mem_union_left _ hf,eq⟩
    · obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
      obtain ⟨f,hf,eq⟩ := mem_gmap.mp hj
      exact ⟨.inr j,f,mem_union_left _ hf,eq⟩
  · obtain ⟨c,hc,he⟩ := mem_biUnion.mp anti
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hc
    have h : e∈antiU D Z.toACAbsorber (idx D (.inl i)) := mem_biUnion.mpr ⟨c,hi,he⟩
    rw [←gmap_ACg'] at h
    obtain ⟨f,hf,eq⟩ := mem_gmap.mp h
    exact ⟨.inl i,f,mem_union_right _ hf,eq⟩

include ordered in
theorem added_rainbow (e : Finset (VT D Z.toACAbsorber)) (he : e∈Abs D Z.toACAbsorber) :
    Rainbow (gluedPart D Z part) e := by
  obtain ⟨t,f,hf,rfl⟩ := face_source D Z e he
  apply rainbow_map _ (glued_part D Z part ordered t)
  rcases mem_union.mp hf with h | h
  · exact Z.typed _ h
  · exact anti_faces Z _ h

theorem decomposition_rainbow {W : Type*} [DecidableEq W] (c : W→Fin q) {A Q : Finset (Finset W)}
    (dec : IsDecomposition q r A Q) (hr : 2≤r) (rq : r≤q) (typed : ∀ e∈A,Rainbow c e) :
    ∀ B∈Q,Rainbow c B := by
  intro B hB x hx y hy eq
  have sub : {x,y}⊆B := insert_subset hx (singleton_subset_iff.mpr hy)
  have card : ({x,y} : Finset W).card≤r := (card_insert_le ..).trans (by simpa using hr)
  obtain ⟨e,contains,inside,size⟩ := exists_subsuperset_card_eq sub card ((dec.card_eq B hB) ▸ rq)
  have he := dec.cliqueEdges_subset hB (mem_powersetCard.mpr ⟨inside,size⟩)
  exact typed e he (contains (by simp)) (contains (by simp)) eq

end DesignThresholds.PartiteAbsorber
