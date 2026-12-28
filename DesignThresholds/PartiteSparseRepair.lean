module

public import DesignThresholds.PartiteSparse

@[expose] public section

/-! One-site adaptive replacement of an actual rooted partite absorber.
Occurrences retain physical faces, old parts and all parent dependencies. -/
noncomputable section
namespace DesignThresholds.PartiteAbsorber.Repair
open Finset RefinedAbsorption Template Replacement
open scoped Classical

abbrev Face (q n : ℕ) := Finset (Fin q×Fin n)
abbrev Source (S : Type*) (q n : ℕ) := S×Face q n

structure Row (S : Type*) (q n h b : ℕ) where
  site : S
  owner : Face q n
  parents : Finset (Face q n)
  key : Fin b
  face : Face q n
  old : Face q n
  size : face.card=h+1
  rooted : old⊆owner
  inside : old⊆face
  belongs : owner∈parents

variable {S : Type*} [DecidableEq S] {q n h b : ℕ}

def sources (site : S) (J : Finset (Face q n)) := J.image (Prod.mk site)

def incidence (q n h b : ℕ) (S : Type*) [DecidableEq S] :
    IncidenceMap (Row S q n h b) (Source S q n) (Fin b) (Fin q×Fin n) where
  face := Row.face
  oldPart := Row.old
  parent := fun e=>(e.site,e.owner)
  dependencies := fun e=>sources e.site e.parents
  parent_mem := fun e=>mem_image_of_mem _ e.belongs
  address := Row.key
  parentFace := Prod.snd
  old_in_face := Row.inside
  old_in_parent := Row.rooted

def discarded (site : S) (W extra : Finset (Row S q n h b)) := W.filter (fun e=>e.site=site)∪extra

def kept (site : S) (W extra : Finset (Row S q n h b)) (drops : Finset (Source S q n)) :=
  retained (incidence q n h b S) W (discarded site W extra) drops

@[simp] theorem mem_kept {site : S} {W extra : Finset (Row S q n h b)} {drops : Finset (Source S q n)} {e} :
    e∈kept site W extra drops ↔ e∈W ∧ e.site≠site ∧ e∉extra ∧ Disjoint (sources e.site e.parents) drops := by
  rw [kept,retained,discarded,mem_filter,mem_sdiff,mem_union,mem_filter]
  simp only [incidence]
  tauto

/-- A successful sparse replacement keeps the exact surviving occurrences,
issues the new rooted rows with a bounded address per parent and supplies both
transversal block states from the same selected assignment. -/
theorem replace_site {N : ℕ} {O : Face q n} {J : Finset (Face q n)} (c : ColoredRooted O J (h+1) N b)
    (site : S) (parents drops : Finset (Source S q n)) (W explicit : Finset (Row S q n h b))
    (G : Set (Face q n)) (forbidden : Finset (Face q n))
    {labels n₀ : ℕ} {B : ℕ→ℝ} {ε δ δ₀ ε₀ M a : ℝ}
    (cal : PlacementCalibration (h+1) (b*2^(h+1)) labels b M a B δ₀ ε₀ n₀)
    (rq : h+1<q) (hn : n₀≤n) (ep : 0<ε) (small : ε≤ε₀) (dp : δ≤δ₀) (ap : 0≤a) (scale : 1≤ε*n)
    (space : O.card+N≤labels) (pool : J⊆O.powersetCard (h+1))
    (legal : ∀ T∈G,T∈partite q n T.card) (oldGood : ∀e∈J,Robust.GoodFace G e)
    (missing : ∀ T∈G,T.card<h → ∀ i:Fin q,i∉T.image Prod.fst →
      ((Robust.missing G (partite q n) T (Bulk.Partite.part n i)).card:ℝ)≤δ*n)
    (ban : ∀ T∈G,T.card=h → (degree forbidden T:ℝ)≤(δ+a*ε)*n)
    (source : ∀ C : Face q n,C.card≤h → (through Prod.snd parents C).card*(b:ℝ)≤M*ε*(n:ℝ)^(h+1-C.card))
    (before : Prefix (incidence q n h b S) {C | C⊆univ ∧ C.card≤h} (fun C=>B C.card*ε*(n:ℝ)^(h+1-C.card)/2) b parents W) :
    let keep := kept site W explicit drops
    ∃ σ : Fin N→Fin q×Fin n, ∃ added : Finset (Row S q n h b), ∃ E Q₀ Q₁ : Finset (Face q n),
      (∀i,(σ i).1=c.part i) ∧ Function.Injective σ ∧ (∀i,σ i∉O) ∧
      E=c.pattern.image (Replacement.realize σ) ∧ E=added.image Row.face ∧
      (∀ e∈added,e.site=site ∧ e.parents=J) ∧
      IsDecomposition q (h+1) E Q₀ ∧ IsDecomposition q (h+1) (J∪E) Q₁ ∧
      E⊆partite q n (h+1) ∧ Q₀∪Q₁⊆partite q n q ∧ E.card≤b ∧ Q₀.card≤b ∧ Q₁.card≤b ∧
      Disjoint E J ∧ (∀e∈E,Robust.GoodFace G e ∧ e∉forbidden ∧ e∉keep.image Row.face) ∧
      Prefix (incidence q n h b S) {C | C⊆univ ∧ C.card≤h} (fun C=>B C.card*ε*(n:ℝ)^(h+1-C.card)/2)
        b ((parents \ drops)∪sources site J) (keep∪added) := by
  intro keep
  let D := incidence q n h b S
  have load := loads_before_placement D univ (g:=h) cal (discarded site W explicit) drops before hn ep.le
    (Or.inr ⟨Nat.lt_succ_self h,scale⟩) (fun C _ sz=>by simpa only [D,incidence,Fintype.card_fin] using source C sz)
  obtain ⟨σ,types,inj,new,_,pass⟩ := c.sparse_place G forbidden Row.face keep cal rq hn ep small dp ap space pool
    legal oldGood missing ban (fun e _=>e.size) (fun C sz=>load C (subset_univ _) sz)
  obtain ⟨E,Q₀,Q₁,er,br,off,on,patternEq,eb,b₀,b₁,_,apart⟩ := c.realize pool σ inj new types
  let addr : ↥c.pattern ↪ Fin b := c.pattern.equivFin.toEmbedding.trans (Fin.castLEEmb c.pattern_bound)
  let chosen (t : ↥c.pattern) := (c.pattern_rows t.property).2.2.2.choose
  have witness (t : ↥c.pattern) : chosen t∈J ∧ t.val.1⊆chosen t := (c.pattern_rows t.property).2.2.2.choose_spec
  let row (t : ↥c.pattern) : Row S q n h b := {
    site := site, owner := chosen t, parents := J, key := addr t
    face := Replacement.realize σ t.val, old := t.val.1
    size := (mem_partite.mp (er (patternEq ▸ mem_image_of_mem _ t.property))).1
    rooted := (witness t).2, inside := subset_union_left, belongs := (witness t).1 }
  let added := univ.image row
  have imageEq : E=added.image Row.face := by
    rw [patternEq]
    ext e
    constructor
    · rintro he
      obtain ⟨t,ht,rfl⟩ := mem_image.mp he
      exact mem_image.mpr ⟨row ⟨t,ht⟩,mem_image_of_mem _ (mem_univ _),rfl⟩
    · intro he
      obtain ⟨_,h,rfl⟩ := mem_image.mp he
      obtain ⟨t,_,rfl⟩ := mem_image.mp h
      exact mem_image_of_mem _ t.property
  have fields (e) (he:e∈added) : e.site=site ∧ e.parents=J := by
    obtain ⟨t,_,rfl⟩ := mem_image.mp he
    exact ⟨rfl,rfl⟩
  refine ⟨σ,added,E,Q₀,Q₁,types,inj,new,patternEq,imageEq,fields,off,on,er,br,eb,b₀,b₁,apart,?_,?_⟩
  · intro e he
    have sz := (mem_partite.mp (er he)).1
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (patternEq ▸ he)
    have full := (pass t ht _ Subset.rfl).2 (by omega)
    exact ⟨fun C sub=>(pass t ht C (subset_of_ssubset sub)).1 (by have lt:=card_lt_card sub;omega) |>.1,full⟩
  · apply before.replace drops (sources site J) (discarded site W explicit) added
    · intro e he
      obtain ⟨a,b⟩ := fields e he
      change sources e.site e.parents⊆_
      rw [a,b]; exact subset_union_right
    · intro e he f hf eq
      obtain ⟨t,_,rfl⟩ := mem_image.mp he
      rcases mem_union.mp hf with old|next
      · have siteEq : site=f.site := congrArg (fun z : Source S q n×Fin b=>z.1.1) eq
        exact ((mem_kept.mp old).2.1 siteEq.symm).elim
      · obtain ⟨s,_,rfl⟩ := mem_image.mp next
        exact congrArg row (addr.injective (congrArg Prod.snd eq))
    · exact card_image_le.trans (by simpa only [card_univ,Fintype.card_coe] using c.pattern_bound)
    · rintro C ⟨_,small⟩ ⟨e,found⟩
      obtain ⟨contain,var⟩ := mem_filter.mp found
      obtain ⟨he,sub⟩ := mem_filter.mp contain
      obtain ⟨t,_,rfl⟩ := mem_image.mp he
      exact ((pass t.val t.property C sub).1 small).2 var

end DesignThresholds.PartiteAbsorber.Repair
