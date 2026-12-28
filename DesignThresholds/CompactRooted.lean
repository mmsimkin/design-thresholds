module

public import DesignThresholds.OrdinaryRooted
public import RefinedAbsorption.Absorber17.Maps

@[expose] public section

/-! Compress the finite support of a two-state rooted absorber, keeping the
original old labels and naming uniformly many fresh variables. -/
noncomputable section
open scoped Classical
namespace DesignThresholds.Template
open RefinedAbsorption Finset

variable {V M : Type} [DecidableEq V] [DecidableEq M]

def pullFamily (e : V ↪ M) (F : Finset (Finset M)) : Finset (Finset V) :=
  F.image (fun s => s.preimage e e.injective.injOn)

omit [DecidableEq M] in
theorem push_pull (e : V ↪ M) (F : Finset (Finset M))
    (within : ∀ t∈F, ∀ x∈t, ∃ v, e v=x) : gmap e (pullFamily e F)=F := by
  have point (t) (ht : t∈F) : (t.preimage e e.injective.injOn).map e=t := by
    ext x
    simp only [mem_map,mem_preimage]
    constructor
    · rintro ⟨y,h,rfl⟩
      exact h
    · intro h
      obtain ⟨v,rfl⟩ := within t ht x h
      exact ⟨v,h,rfl⟩
  ext t
  simp only [mem_gmap,pullFamily,mem_image]
  exact ⟨fun ⟨_,⟨b,hb,rfl⟩,eq⟩ => ((point b hb).symm.trans eq) ▸ hb,
    fun h => ⟨_,⟨t,h,rfl⟩,point t h⟩⟩

theorem gmap_comp {A B C : Type*} (f : A ↪ B) (g : B ↪ C) (F : Finset (Finset A)) :
    gmap g (gmap f F) = gmap (f.trans g) F := by
  unfold gmap
  rw [map_map]
  congr 1
  apply Function.Embedding.ext
  intro s
  exact map_map ..

theorem decomposition_pull {q r : ℕ} {F G : Finset (Finset V)} (e : V ↪ M)
    (h : IsDecomposition q r (gmap e F) (gmap e G)) : IsDecomposition q r F G := by
  refine ⟨fun f hf => (card_map e).symm.trans (h.rgraph _ (map_mem_gmap.mpr hf)),
    fun g hg => (card_map e).symm.trans (h.card_eq _ (map_mem_gmap.mpr hg)),?_⟩
  intro t sz
  have eq := h.mult_eq (t.map e) ((card_map e).trans sz)
  rw [cliqueMult,gmap,filter_map,card_map] at eq
  simpa only [Function.comp_def,mapEmb_toEmb_apply,map_subset_map,map_mem_gmap,cliqueMult] using eq

def rootedRows (O : Finset V) (J : Finset (Finset V)) : Finset (Finset ↥O) :=
  pullFamily (Function.Embedding.subtype _) J

theorem rootedRows_eq (O : Finset V) (J : Finset (Finset V)) {r : ℕ} (pool : J⊆O.powersetCard r) :
    gmap (Function.Embedding.subtype _) (rootedRows O J) = J :=
  push_pull _ J (fun _ ht x hx => ⟨⟨x,(mem_powersetCard.mp (pool ht)).1 hx⟩,rfl⟩)

/-- A single named pattern, containing both block decompositions and the
extra physical faces tested during sparse placement. -/
structure CompactRooted (O : Finset V) (J : Finset (Finset V)) (q r N b : ℕ) where
  extra : Finset (Finset (↥O ⊕ Fin N))
  inactive : Finset (Finset (↥O ⊕ Fin N))
  active : Finset (Finset (↥O ⊕ Fin N))
  off : IsDecomposition q r extra inactive
  on : IsDecomposition q r (gmap Function.Embedding.inl (rootedRows O J) ∪ extra) active
  sizes : extra.card≤b ∧ inactive.card≤b ∧ active.card≤b
  roots : ∀ f∈extra, f.toRight.Nonempty ∧ ∃ e∈J, f.toLeft.map (Function.Embedding.subtype _) ⊆ e

private theorem count_vertices (F : Finset (Finset M)) (k : ℕ) (rank : ∀ f∈F, f.card=k) :
    (F.biUnion id).card ≤ F.card*k := (card_biUnion_le ..).trans (sum_const_nat rank).le

/-- Rename every used fresh label injectively into Fin (br+2bq). The cap
is chosen before the old labels, their embedding and the ambient type. -/
theorem compact_rooted (O : Finset V) (J : Finset (Finset V)) (j : V ↪ M) {q r b : ℕ}
    (E Q₀ Q₁ : Finset (Finset M)) (pool : J⊆O.powersetCard r)
    (off : IsDecomposition q r E Q₀) (on : IsDecomposition q r (gmap j J ∪ E) Q₁)
    (eb : E.card≤b) (b₀ : Q₀.card≤b) (b₁ : Q₁.card≤b)
    (roots : ∀f∈E, ¬ f⊆O.map j ∧ ∃e∈J, f∩O.map j⊆e.map j) :
    Nonempty (CompactRooted O J q r (b*r+2*b*q) b) := by
  classical
  let used := E.biUnion id ∪ Q₀.biUnion id ∪ Q₁.biUnion id
  let W := used \ O.map j
  have cap : W.card≤b*r+2*b*q := by
    have small := (card_le_card (sdiff_subset : W⊆used)).trans (card_union_le ..)
    have e := (count_vertices E r off.rgraph).trans (Nat.mul_le_mul_right r eb)
    have a := (count_vertices Q₀ q off.card_eq).trans (Nat.mul_le_mul_right q b₀)
    have c := (count_vertices Q₁ q on.card_eq).trans (Nat.mul_le_mul_right q b₁)
    have split := card_union_le (E.biUnion id) (Q₀.biUnion id)
    rw [show 2*b*q = b*q+b*q by ring]
    change W.card ≤ (E.biUnion id ∪ Q₀.biUnion id).card + (Q₁.biUnion id).card at small
    omega
  let old : ↥O ↪ M := (Function.Embedding.subtype _).trans j
  let seed : ↥O ⊕ ↥W ↪ M := Copies.Named.evaluation old Subtype.val Subtype.val_injective
    (fun w o eq => (mem_sdiff.mp w.property).2 (eq ▸ mem_map.mpr ⟨o.val,o.property,rfl⟩))
  have covered (x : M) (h : x∈used) : ∃ v, seed v=x := by
    by_cases isOld : x∈O.map j
    · obtain ⟨a,ha,rfl⟩ := mem_map.mp isOld
      exact ⟨Sum.inl ⟨a,ha⟩,rfl⟩
    · exact ⟨Sum.inr ⟨x,mem_sdiff.mpr ⟨h,isOld⟩⟩,rfl⟩
  have eSupp : ∀ t∈E, ∀ x∈t, ∃ v, seed v=x := fun t ht x hx =>
    covered x (mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨t,ht,hx⟩)))
  have q₀Supp : ∀ t∈Q₀, ∀ x∈t, ∃ v, seed v=x := fun t ht x hx =>
    covered x (mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨t,ht,hx⟩)))
  have q₁Supp : ∀ t∈Q₁, ∀ x∈t, ∃ v, seed v=x := fun t ht x hx =>
    covered x (mem_union_right _ (mem_biUnion.mpr ⟨t,ht,hx⟩))
  let eLocal := pullFamily seed E
  let aLocal := pullFamily seed Q₀
  let bLocal := pullFamily seed Q₁
  have eEq := push_pull seed E eSupp
  have aEq := push_pull seed Q₀ q₀Supp
  have bEq := push_pull seed Q₁ q₁Supp
  let source := rootedRows O J
  have sourceEq : gmap seed (gmap Function.Embedding.inl source)=gmap j J := by
    rw [←rootedRows_eq O J pool,gmap_comp,gmap_comp]
    rfl
  have offLocal : IsDecomposition q r eLocal aLocal := decomposition_pull seed (by simpa only [eLocal,aLocal,eEq,aEq] using off)
  have onLocal : IsDecomposition q r (gmap Function.Embedding.inl source ∪ eLocal) bLocal :=
    decomposition_pull seed (by simpa only [gmap_union,sourceEq,eLocal,bLocal,eEq,bEq] using on)
  let fresh : ↥W ↪ Fin (b*r+2*b*q) := W.equivFin.toEmbedding.trans (Fin.castLEEmb cap)
  let pad := Function.Embedding.sumMap (Function.Embedding.refl ↥O) fresh
  have same : gmap pad (gmap Function.Embedding.inl source)=gmap Function.Embedding.inl source := by
    rw [gmap_comp]
    rfl
  refine ⟨⟨gmap pad eLocal,gmap pad aLocal,gmap pad bLocal,offLocal.gmap pad,?_,?_,?_⟩⟩
  · simpa only [gmap_union,same] using onLocal.gmap pad
  · simp only [gmap,card_map,eLocal,aLocal,bLocal,pullFamily]
    exact ⟨card_image_le.trans eb,card_image_le.trans b₀,card_image_le.trans b₁⟩
  · intro f hf
    obtain ⟨v,hv,rfl⟩ := mem_gmap.mp hf
    have original : v.map seed∈E := eEq ▸ map_mem_gmap.mpr hv
    obtain ⟨free,e,he,owner⟩ := roots (v.map seed) original
    refine ⟨?_,e,he,?_⟩
    · obtain ⟨x,hx,notOld⟩ := not_subset.mp free
      obtain ⟨o|w,hw,rfl⟩ := mem_map.mp hx
      · exact (notOld (mem_map.mpr ⟨o.val,o.property,rfl⟩)).elim
      · exact ⟨fresh w,mem_toRight.mpr (mem_map.mpr ⟨Sum.inr w,hw,rfl⟩)⟩
    · intro x hx
      obtain ⟨o,ho,rfl⟩ := mem_map.mp hx
      obtain ⟨z,hz,eq⟩ := mem_map.mp (mem_toLeft.mp ho)
      cases z with
      | inr v => cases eq
      | inl a =>
        have ao : a=o := Sum.inl.inj eq
        subst a
        exact (mem_map' j).mp (owner (mem_inter.mpr
          ⟨mem_map.mpr ⟨Sum.inl o,hz,rfl⟩,mem_map.mpr ⟨o.val,o.property,rfl⟩⟩))

namespace CompactRooted

variable {O : Finset V} {J : Finset (Finset V)} {q r N b : ℕ}

def pattern (c : CompactRooted O J q r N b) : Finset (Replacement.NamedSet (Fin N) V) :=
  c.extra.image (Copies.Named.decode (Function.Embedding.subtype _))

theorem pattern_bound (c : CompactRooted O J q r N b) : c.pattern.card≤b :=
  card_image_le.trans c.sizes.1

theorem pattern_rows (c : CompactRooted O J q r N b) {t} (mem : t∈c.pattern) :
    Replacement.arity t=r ∧ t.2.Nonempty ∧ t.1⊆O ∧ ∃ f∈J, t.1⊆f := by
  obtain ⟨f,hf,rfl⟩ := mem_image.mp mem
  obtain ⟨fresh,e,he,sub⟩ := c.roots f hf
  refine ⟨(Copies.Named.decode_arity _ _).trans (c.off.rgraph f hf),fresh,?_,e,he,sub⟩
  intro x h
  obtain ⟨o,_,rfl⟩ := mem_map.mp h
  exact o.property

/-- The same physical assignment transports both states of the named
absorber. Every old ingredient face is recovered as its original set. -/
theorem realized (c : CompactRooted O J q r N b) (rank : J⊆O.powersetCard r)
    (σ : Fin N→V) (inj : Function.Injective σ) (offOld : ∀ i, σ i∉O) :
    let E := c.pattern.image (Replacement.realize σ)
    ∃ Q₀ Q₁ : Finset (Finset V), IsDecomposition q r E Q₀ ∧ IsDecomposition q r (J∪E) Q₁ ∧
       Q₀.card≤b ∧ Q₁.card≤b := by
  classical
  let val := Function.Embedding.subtype (fun v => v∈O)
  let φ := Copies.Named.evaluation val σ inj (fun i o eq => offOld i (eq ▸ o.property))
  have fixed : gmap φ (gmap Function.Embedding.inl (rootedRows O J))=J := by
    rw [gmap_comp]
    exact rootedRows_eq O J rank
  have families : c.pattern.image (Replacement.realize σ) = gmap φ c.extra := by
    ext e
    simp only [pattern,mem_image,mem_gmap]
    constructor
    · rintro ⟨t,⟨b,hb,rfl⟩,rfl⟩
      exact ⟨b,hb,(Copies.Named.realize_decode val b σ inj (fun i o eq => offOld i (eq ▸ o.property))).symm⟩
    · rintro ⟨b,hb,rfl⟩
      exact ⟨_,⟨b,hb,rfl⟩,Copies.Named.realize_decode val b σ inj (fun i o eq => offOld i (eq ▸ o.property))⟩
  dsimp only
  rw [families]
  refine ⟨gmap φ c.inactive,gmap φ c.active,c.off.gmap φ,?_,?_,?_⟩
  · simpa only [gmap_union,fixed] using c.on.gmap φ
  · simpa only [gmap,card_map] using c.sizes.2.1
  · simpa only [gmap,card_map] using c.sizes.2.2

end CompactRooted

/-- Uniform rooted absorbers already expressed in the finite variable type
accepted by sparse placement, for every ordinary divisible bounded root. -/
theorem ordinary_compact_rooted (q r h : ℕ) (hr : 1≤r) (rq : r<q) :
    ∃ b N : ℕ, ∀ (V : Type) [DecidableEq V] (O : Finset V) (J : Finset (Finset V)),
      O.card≤h → J⊆O.powersetCard r → IsDivisible q r J → Nonempty (CompactRooted O J q r N b) := by
  obtain ⟨b,build⟩ := ordinary_rooted_absorber q r h hr rq
  refine ⟨b,b*r+2*b*q,?_⟩
  intro V _ O J size rank div
  obtain ⟨E,Q₀,Q₁,off,on,e,a,b,roots⟩ := build V O J size rank div
  exact compact_rooted O J (rootedInclusion V q r) E Q₀ Q₁ rank off on e a b roots

end DesignThresholds.Template
