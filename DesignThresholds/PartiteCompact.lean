module

public import DesignThresholds.PartiteGround
public import DesignThresholds.CompactRooted
public import DesignThresholds.PartiteAntiClique
public import DesignThresholds.PlacedStates
public import DesignThresholds.Shared.CommonResidual

@[expose] public section

/-! Compress both states of a partite rooted absorber to the fresh vertices
actually used by its added faces. Each named variable has one prescribed part. -/
noncomputable section
namespace DesignThresholds.PartiteAbsorber
open Finset RefinedAbsorption Template
open scoped Classical
variable {q r n : ℕ}

structure ColoredRooted (O : Finset (Fin q×Fin n)) (J : Finset (Finset (Fin q×Fin n))) (r N b : ℕ) extends CompactRooted O J q r N b where
  part : Fin N→Fin q
  rainbow : ∀ Q∈inactive∪active,Rainbow (Sum.elim (fun o : ↥O=>o.val.1) part) Q

private theorem block_support {W : Type} [DecidableEq W] {E Q : Finset (Finset W)} (d : IsDecomposition q r E Q)
    (hr : 1≤r) (rq : r≤q) {B v} (hb : B∈Q) (hv : v∈B) : ∃ e∈E,v∈e := by
  obtain ⟨e,inc,sub,sz⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hv)
    (by rw [card_singleton]; exact hr) (rq.trans_eq (d.card_eq B hb).symm)
  exact ⟨e,d.cliqueEdges_subset hb (mem_powersetCard.mpr ⟨sub,sz⟩),inc (mem_singleton_self _)⟩

private theorem block_count {W : Type} [DecidableEq W] {E Q : Finset (Finset W)} (d : IsDecomposition q r E Q)
    (rq : r≤q) : Q.card≤E.card := by
  obtain ⟨pack,cover⟩ := Template.decomp_matching d
  rw [←cover,Shared.card_covered_matching (powersetCard r) pack (d:=q.choose r)
    (fun B hB=>by rw [card_powersetCard,d.card_eq B hB])]
  exact Nat.le_mul_of_pos_right _ (Nat.choose_pos rq)

/-- The compression records both decompositions unchanged up to injective
relabelling. Its fresh width depends only on the number of added faces. -/
theorem compress {W : Type} [DecidableEq W] (O : Finset (Fin q×Fin n)) (J : Finset (Finset (Fin q×Fin n)))
    (j : (Fin q×Fin n)↪W) (c : W→Fin q) (colorOld : ∀ v,c (j v)=v.1)
    (E Q₀ Q₁ : Finset (Finset W)) (hr : 1≤r) (rq : r≤q) (pool : J⊆O.powersetCard r)
    (off : IsDecomposition q r E Q₀) (on : IsDecomposition q r (E∪gmap j J) Q₁)
    (rainbow : ∀Q∈Q₀∪Q₁,Rainbow c Q)
    (root : ∀f∈E,(∃v∈f,v∉O.map j) ∧ ∃ e∈J,∀v∈O,j v∈f → v∈e) :
    ∃ N≤r*E.card,Nonempty (ColoredRooted O J r N (E.card+J.card)) := by
  let U := E.biUnion id \ O.map j
  have width : U.card≤r*E.card := by
    have sz := (card_biUnion_le (s:=E) (t:=id)).trans_eq (sum_const_nat off.rgraph)
    exact (card_le_card (sdiff_subset : U⊆E.biUnion id)).trans (by simpa [Nat.mul_comm] using sz)
  let src : ↥O ↪ W := (Function.Embedding.subtype _).trans j
  let fresh : Fin U.card ↪ W := U.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have freshU (i : Fin U.card) : fresh i∈U := (U.equivFin.symm i).property
  let seed : ↥O ⊕ Fin U.card ↪ W := Copies.Named.evaluation src fresh fresh.injective
    (fun i o eq=>(mem_sdiff.mp (freshU i)).2 (eq ▸ mem_map.mpr ⟨o,o.property,rfl⟩))
  let tag (i : Fin U.card) := c (fresh i)
  have tags (k) : c (seed k)=Sum.elim (fun o : ↥O=>o.val.1) tag k := by
    cases k with
    | inl o => exact colorOld o
    | inr i => rfl
  have fromO {x} (xo : x∈O.map j) : ∃v,seed v=x := by
    obtain ⟨o,ho,rfl⟩ := mem_map.mp xo
    exact ⟨Sum.inl ⟨o,ho⟩,rfl⟩
  have eSupp (f) (hf:f∈E) (x) (hx:x∈f) : ∃v,seed v=x := by
    by_cases xo : x∈O.map j
    · exact fromO xo
    · let v : ↥U := ⟨x,mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨f,hf,hx⟩,xo⟩⟩
      exact ⟨Sum.inr (U.equivFin v),congrArg Subtype.val (U.equivFin.symm_apply_apply v)⟩
  have q₀Supp (b) (hb:b∈Q₀) (x) (hx:x∈b) : ∃v,seed v=x := by
    obtain ⟨f,hf,hx⟩ := block_support off hr rq hb hx
    exact eSupp f hf x hx
  have q₁Supp (b) (hb:b∈Q₁) (x) (hx:x∈b) : ∃v,seed v=x := by
    obtain ⟨f,hf,hx⟩ := block_support on hr rq hb hx
    rcases mem_union.mp hf with he|hj
    · exact eSupp f he x hx
    · obtain ⟨e,he,rfl⟩ := mem_gmap.mp hj
      exact fromO ((map_subset_map.mpr (mem_powersetCard.mp (pool he)).1) hx)
  let ex := pullFamily seed E
  let inact := pullFamily seed Q₀
  let act := pullFamily seed Q₁
  have eEq := push_pull seed E eSupp
  have aEq := push_pull seed Q₀ q₀Supp
  have bEq := push_pull seed Q₁ q₁Supp
  have sEq : gmap seed (gmap Function.Embedding.inl (rootedRows O J))=gmap j J := by
    conv_rhs => rw [←rootedRows_eq O J pool]
    rw [gmap_comp,gmap_comp];rfl
  have card1 := (block_count on rq).trans (card_union_le ..)
  have cap (F : Finset (Finset W)) : (pullFamily seed F).card≤F.card := card_image_le
  refine ⟨U.card,width,⟨⟨⟨ex,inact,act,?_,?_,?_,?_⟩,tag,?_⟩⟩⟩
  · exact decomposition_pull seed (by simpa only [ex,inact,eEq,aEq] using off)
  · apply decomposition_pull seed
    rw [gmap_union,union_comm,sEq]
    simpa only [ex,act,eEq,bEq] using on
  · exact ⟨(cap E).trans (Nat.le_add_right ..),(cap Q₀).trans ((block_count off rq).trans (Nat.le_add_right ..)),
      (cap Q₁).trans (by simpa [gmap] using card1)⟩
  · intro f hf
    have he : f.map seed∈E := eEq ▸ map_mem_gmap.mpr hf
    obtain ⟨⟨x,hx,new⟩,e,ej,sub⟩ := root _ he
    refine ⟨?_,e,ej,?_⟩
    · obtain ⟨o|i,hv,rfl⟩ := mem_map.mp hx
      · exact (new (mem_map.mpr ⟨o,o.property,rfl⟩)).elim
      · exact ⟨i,mem_toRight.mpr hv⟩
    · intro v h
      obtain ⟨o,ho,rfl⟩ := mem_map.mp h
      exact sub o o.property (mem_map.mpr ⟨Sum.inl o,mem_toLeft.mp ho,rfl⟩)
  · intro b hb x hx y hy same
    have orig : b.map seed∈Q₀∪Q₁ := by
      rcases mem_union.mp hb with inactive|active
      · exact mem_union_left _ (aEq ▸ map_mem_gmap.mpr inactive)
      · exact mem_union_right _ (bEq ▸ map_mem_gmap.mpr active)
    exact seed.injective (rainbow _ orig (mem_map.mpr ⟨x,hx,rfl⟩) (mem_map.mpr ⟨y,hy,rfl⟩)
      ((tags x).trans (same.trans (tags y).symm)))

end DesignThresholds.PartiteAbsorber

namespace DesignThresholds.PartiteAbsorber
open Finset RefinedAbsorption Template
open scoped Classical
variable {q r n N b : ℕ}
variable {O : Finset (Fin q×Fin n)} {J : Finset (Finset (Fin q×Fin n))}

namespace ColoredRooted

theorem widen (c : ColoredRooted O J r N b) {b' : ℕ} (le : b≤b') : Nonempty (ColoredRooted O J r N b') :=
  ⟨{ c with sizes := ⟨c.sizes.1.trans le,c.sizes.2.1.trans le,c.sizes.2.2.trans le⟩ }⟩

/-- Every admissible part-respecting placement realizes both states. The
physical extra faces have fresh labels and stay rooted in actual members of J. -/
theorem realize (c : ColoredRooted O J r N b) (pool : J⊆O.powersetCard r)
    (σ : Fin N→(Fin q×Fin n)) (inj : Function.Injective σ) (offOld : ∀i,σ i∉O) (types : ∀i,(σ i).1=c.part i) :
    ∃ E Q₀ Q₁ : Finset (Finset (Fin q×Fin n)), E⊆partite q n r ∧ Q₀∪Q₁⊆partite q n q ∧
      IsDecomposition q r E Q₀ ∧ IsDecomposition q r (J∪E) Q₁ ∧
      E=c.pattern.image (Replacement.realize σ) ∧ E.card≤b ∧ Q₀.card≤b ∧ Q₁.card≤b ∧
      (∀ f∈E,(∃x∈f,x∉O) ∧ ∃ e∈J,f∩O⊆e) ∧ Disjoint E J := by
  let val := Function.Embedding.subtype (fun v=>v∈O)
  let φ := Copies.Named.evaluation val σ inj (fun i o eq=>offOld i (eq ▸ o.property))
  have fixed : gmap φ (gmap Function.Embedding.inl (rootedRows O J))=J := by
    rw [gmap_comp];exact rootedRows_eq O J pool
  have families : gmap φ c.extra=c.pattern.image (Replacement.realize σ) := by
    ext e
    simp only [CompactRooted.pattern,mem_image,mem_gmap]
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact ⟨_,⟨b,hb,rfl⟩,Copies.Named.realize_decode val b σ inj (fun i o eq=>offOld i (eq ▸ o.property))⟩
    · rintro ⟨t,⟨b,hb,rfl⟩,rfl⟩
      exact ⟨b,hb,(Copies.Named.realize_decode val b σ inj (fun i o eq=>offOld i (eq ▸ o.property))).symm⟩
  have color (v) : (φ v).1=Sum.elim (fun o : ↥O=>o.val.1) c.part v := by
    cases v with
    | inl o => rfl
    | inr i => exact types i
  have blocks : gmap φ c.inactive∪gmap φ c.active⊆partite q n q := by
    rw [←gmap_union]
    intro B hb
    obtain ⟨a,ha,rfl⟩ := mem_gmap.mp hb
    have typed : Rainbow Prod.fst (a.map φ) := rainbow_map φ color (c.rainbow a ha)
    have size : a.card=q := (mem_union.mp ha).elim (c.off.card_eq a) (c.on.card_eq a)
    exact mem_partite.mpr ⟨(card_map _).trans size,(card_image_of_injOn typed).trans ((card_map _).trans size)⟩
  have off := c.off.gmap φ
  have root (f) (hf : f∈gmap φ c.extra) : (∃x∈f,x∉O) ∧ ∃ e∈J,f∩O⊆e := by
    obtain ⟨a,ha,rfl⟩ := mem_gmap.mp hf
    obtain ⟨⟨i,hi⟩,e,he,sub⟩ := c.roots a ha
    refine ⟨⟨σ i,mem_map.mpr ⟨Sum.inr i,mem_toRight.mp hi,rfl⟩,offOld i⟩,e,he,?_⟩
    intro x hx
    obtain ⟨mapped,old⟩ := mem_inter.mp hx
    obtain ⟨o|k,hv,rfl⟩ := mem_map.mp mapped
    · exact sub (mem_map.mpr ⟨o,mem_toLeft.mpr hv,rfl⟩)
    · exact (offOld k old).elim
  refine ⟨_,_,_,?_,blocks,off,?_,families,?_,?_,?_,root,?_⟩
  · intro f hf
    have cov := (Template.decomp_matching off).2
    obtain ⟨Q,hQ,sub⟩ := (Shared.mem_covered _).mp (cov ▸ hf)
    rw [←(mem_powersetCard.mp sub).2]
    exact Bulk.Partite.downward (blocks (mem_union_left _ hQ)) (mem_powersetCard.mp sub).1
  · simpa only [gmap_union,fixed] using c.on.gmap φ
  · simpa only [gmap,card_map] using c.sizes.1
  · simpa only [gmap,card_map] using c.sizes.2.1
  · simpa only [gmap,card_map] using c.sizes.2.2
  · apply disjoint_left.mpr
    intro f he hj
    obtain ⟨x,hx,out⟩ := (root f he).1
    exact out ((mem_powersetCard.mp (pool hj)).1 hx)

theorem assignment (c : ColoredRooted O J r N b) (room : O.card+N≤n) :
    ∃σ : Fin N→(Fin q×Fin n),Function.Injective σ ∧ (∀i,σ i∉O) ∧ ∀i,(σ i).1=c.part i := by
  let free := (univ : Finset (Fin n)) \ O.image Prod.snd
  have enough : N≤free.card := by
    have old := card_image_le (s:=O) (f:=Prod.snd)
    simp only [free,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  let pick : Fin N ↪ Fin n := ((Fin.castLEEmb enough).trans free.equivFin.symm.toEmbedding).trans (Function.Embedding.subtype _)
  refine ⟨fun i=>(c.part i,pick i),fun i j eq=>pick.injective (congrArg Prod.snd eq),?_,fun _=>rfl⟩
  intro i hi
  have out := (mem_sdiff.mp (free.equivFin.symm (Fin.castLEEmb enough i)).property).2
  exact out (mem_image_of_mem Prod.snd hi)

end ColoredRooted
end DesignThresholds.PartiteAbsorber
