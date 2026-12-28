module

public import DesignThresholds.PartiteAbsorberColors
public import DesignThresholds.PartiteMultiBalance

@[expose] public section

/-! The two physical states and the rooted old-subset condition on the
coloured anti-clique construction. The size bound counts occurrences in the
signed filling and is independent of the original ambient order. -/
noncomputable section
namespace DesignThresholds.PartiteAbsorber
open Finset RefinedAbsorption
open RefinedAbsorption.Absorber17
open scoped Classical
variable {q r : ℕ} {V : Type} [DecidableEq V] {J : Finset (Finset V)}
variable (D : MultiData q r V J) (Z : Gadget q r)
local notation "W" => VT D Z.toACAbsorber
local notation "extra" => Abs D Z.toACAbsorber

private theorem inl_source (t) (x : Z.T) (v : V) (eq : gE D Z.toACAbsorber t x=Sum.inl v) :
    v∈univ.map (emb D t) := by
  change gf D Z.toACAbsorber t x=Sum.inl v at eq
  rcases ac_kind Z.toACAbsorber x with ⟨i,rfl⟩ | ⟨I,hI,s,rfl⟩ | ⟨hx,hy⟩
  · rw [gf_rv] at eq
    exact mem_map.mpr ⟨i,mem_univ _,Sum.inl_injective eq⟩
  · rw [gf_yv _ _ _ hI] at eq
    contradiction
  · rw [gf_fresh _ _ _ hx hy] at eq
    contradiction

theorem old_in_one_face (old : Finset V)
    (rooted : ∀ t,∃ e∈J,(univ.map (emb D t))∩old⊆e) (f : Finset W) (hf : f∈extra) :
    ∃ e∈J,∀ v∈old,Sum.inl v∈f → v∈e := by
  obtain ⟨t,b,_,rfl⟩ := face_source D Z f hf
  obtain ⟨e,he,sub⟩ := rooted t
  refine ⟨e,he,?_⟩
  intro v hv mem
  obtain ⟨x,_,hx⟩ := mem_map.mp mem
  exact sub (mem_inter.mpr ⟨inl_source D Z t x v hx,hv⟩)

theorem added_has_fresh (f : Finset W) (hf : f∈extra) : ∃ x∈f,∀ v : V,x≠Sum.inl v := by
  have rest (t) (h : f∈RestT D Z.toACAbsorber t) : ∃ x∈f,∀ v : V,x≠Sum.inl v := by
    obtain ⟨x,hx,y,rfl⟩ := RestT_fresh D Z.toACAbsorber t f h
    exact ⟨_,hx,fun _ => Sum.inr_ne_inl⟩
  rcases mem_union.mp hf with both | anti
  · rcases mem_union.mp both with h | h <;> obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    · exact rest (.inl i) hi
    · exact rest (.inr i) hi
  · obtain ⟨c,hc,he⟩ := mem_biUnion.mp anti
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hc
    obtain ⟨s,hs⟩ := anti_has_y D Z.toACAbsorber (valid_idx D (.inl i) c hi).1 he
    exact ⟨_,hs,fun _ => Sum.inr_ne_inl⟩

theorem added_count : (extra).card≤(D.k₁+D.k₂)*(Z.Rest ∪ ACg Z.toACAbsorber).card := by
  let members := Z.Rest ∪ ACg Z.toACAbsorber
  let all := univ.biUnion (fun t : Fin D.k₁⊕Fin D.k₂ => gmap (gE D Z.toACAbsorber t) members)
  have sub : extra⊆all := by
    intro f hf
    obtain ⟨t,b,member,eq⟩ := face_source D Z f hf
    exact mem_biUnion.mpr ⟨t,mem_univ _,mem_gmap.mpr ⟨b,member,eq⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le.trans (by
    simp [gmap,members,Fintype.card_sum]))

/-- Every switched-on and switched-off block respects the same q parts.
The fixed absorber has no original-only faces. Each old intersection is
contained in a single input face. -/
theorem rooted_states (part : V→Fin q) (old : Finset V) (hr : 2≤r) (rq : r<q)
    (rank : IsRGraph r J) (legal : ∀ e∈J,Rainbow part e)
    (ordered : ∀ t k,part (emb D t k)=k)
    (rooted : ∀ t,∃ e∈J,(univ.map (emb D t))∩old⊆e) :
    ∃ off on : Finset (Finset W),
      IsDecomposition q r extra off ∧ IsDecomposition q r (extra ∪ Lc D Z.toACAbsorber J) on ∧
      (∀ B∈off ∪ on,Rainbow (gluedPart D Z part) B) ∧
      (∀ f∈extra,∃ x∈f,∀ v : V,x≠Sum.inl v) ∧
      (∀ f∈extra,∃ e∈J,∀ v∈old,Sum.inl v∈f → v∈e) ∧
      (extra).card≤(D.k₁+D.k₂)*(Z.Rest ∪ ACg Z.toACAbsorber).card := by
  obtain ⟨off,ho⟩ := Abs_dec D Z.toACAbsorber rq.le
  obtain ⟨on,hi⟩ := Abs_L_dec D Z.toACAbsorber rq rank
  refine ⟨off,on,ho,hi,?_,added_has_fresh D Z,old_in_one_face D Z old rooted,added_count D Z⟩
  intro B hB
  rcases mem_union.mp hB with h | h
  · exact decomposition_rainbow _ ho hr rq.le (added_rainbow D Z part ordered) B h
  · apply decomposition_rainbow _ hi hr rq.le _ B h
    rintro e he
    rcases mem_union.mp he with he | he
    · exact added_rainbow D Z part ordered e he
    · change e∈gmap Function.Embedding.inl J at he
      obtain ⟨f,hf,rfl⟩ := mem_gmap.mp he
      exact rainbow_map _ (fun _ => rfl) (legal f hf)

end DesignThresholds.PartiteAbsorber
