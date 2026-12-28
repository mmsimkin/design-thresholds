module

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic
public import DesignThresholds.Basic
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! Rank-one partite templates: matching arbitrary equally sized optional
sets on two sides via neighborhoods in the permanently present cores. -/
noncomputable section
namespace DesignThresholds.RankOne
open Finset
open scoped Classical
variable {V W : Type*} [DecidableEq V] [DecidableEq W]

def neighbors (edges : V→W→Prop) (s : Finset V) (pool : Finset W) :=
  pool.filter fun y => ∃ x∈s,edges x y

theorem flexible_matching (edges : V→W→Prop) (Lfixed L : Finset V) (Rfixed R : Finset W)
    (left : Lfixed⊆L) (right : Rfixed⊆R) (same : L.card=R.card)
    (expandL : ∀ S⊆L,2*S.card≤L.card+1 → S.card≤(neighbors edges S Rfixed).card)
    (expandR : ∀ S⊆R,2*S.card≤R.card+1 → S.card≤(neighbors (Function.swap edges) S Lfixed).card) :
    ∃ f : ↥L ≃ ↥R,∀ i : L,edges i (f i) := by
  let choice (x : L) := (univ : Finset R).filter (fun y : R => edges x.val y.val)
  have hall (a : Finset V) (incl : a⊆L) : a.card≤(neighbors edges a R).card := by
    have near : neighbors edges a R⊆R := filter_subset ..
    by_cases small : 2*a.card≤L.card+1
    · exact (expandL a incl small).trans (card_le_card (filter_subset_filter _ right))
    by_contra! short
    let k := R.card-a.card+1
    have cap := card_le_card incl
    have size : k≤(R \ neighbors edges a R).card := by
      rw [card_sdiff_of_subset near]; dsimp [k]; omega
    obtain ⟨T,sub,count⟩ := exists_subset_card_eq size
    have lower := expandR T (sub.trans sdiff_subset) (by rw [count]; dsimp [k]; omega)
    have opp : neighbors (Function.swap edges) T Lfixed⊆L \ a := by
      intro x hx
      obtain ⟨fixed,y,hy,ed⟩ := mem_filter.mp hx
      exact mem_sdiff.mpr ⟨left fixed,fun xa => (mem_sdiff.mp (sub hy)).2
        (mem_filter.mpr ⟨(mem_sdiff.mp (sub hy)).1,x,xa,ed⟩)⟩
    have upper := lower.trans (card_le_card opp)
    rw [card_sdiff_of_subset incl,count] at upper
    dsimp [k] at upper
    omega
  obtain ⟨f,inj,fits⟩ := (all_card_le_biUnion_card_iff_existsInjective' choice).mp (by
    intro X
    have h := hall (X.map (Function.Embedding.subtype _)) (fun _ mem => by
      obtain ⟨x,_,rfl⟩ := mem_map.mp mem; exact x.property)
    rw [card_map] at h
    have eq : neighbors edges (X.map (Function.Embedding.subtype _)) R =
        (X.biUnion choice).map (Function.Embedding.subtype _) := by
      ext y
      constructor
      · intro hy
        obtain ⟨inR,x,hx,edge⟩ := mem_filter.mp hy
        obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
        exact mem_map.mpr ⟨⟨y,inR⟩,mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨mem_univ _,edge⟩⟩,rfl⟩
      · intro hy
        obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
        obtain ⟨u,hu,uses⟩ := mem_biUnion.mp hv
        exact mem_filter.mpr ⟨v.property,u,mem_map.mpr ⟨u,hu,rfl⟩,(mem_filter.mp uses).2⟩
    simpa only [eq,card_map] using h)
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by simpa using same⟩),?_⟩
  exact fun i => (mem_filter.mp (fits i)).2


variable {q n : ℕ} {T : Type*} [DecidableEq T]

def block (v : Fin q→Fin n) : Finset (Fin q×Fin n) :=
  univ.map ⟨fun i => (i,v i),fun _ _ eq => congrArg Prod.fst eq⟩

@[simp] theorem mem_block {v : Fin q→Fin n} {i : Fin q} {x : Fin n} :
    (i,x)∈block v ↔ v i=x := by
  constructor
  · intro h
    obtain ⟨j,_,eq⟩ := mem_map.mp h
    change (j,v j)=(i,x) at eq
    cases eq; rfl
  · rintro rfl
    exact mem_map.mpr ⟨i,mem_univ _,rfl⟩

theorem block_rank (v : Fin q→Fin n) : block v∈partite q n q := by
  have all : (block v).image Prod.fst=univ := eq_univ_of_forall fun i =>
    mem_image.mpr ⟨(i,v i),mem_block.mpr rfl,rfl⟩
  exact mem_partite.mpr ⟨by simp [block],by simp [all]⟩

def candidates (links : T→Fin q→Finset (Fin n)) (t : T) :=
  (Fintype.piFinset (links t)).image block

def blockPool (slots : Finset T) (links : T→Fin q→Finset (Fin n)) := slots.biUnion (candidates links)

omit [DecidableEq T] in
theorem pool_size (slots : Finset T) (links : T→Fin q→Finset (Fin n)) {d : ℕ}
    (cap : ∀ t∈slots,∀ i,(links t i).card≤d) :
    (blockPool slots links).card≤slots.card*d^q := by
  apply card_biUnion_le_card_mul
  intro t ht
  apply card_image_le.trans
  rw [Fintype.card_piFinset]
  simpa using prod_le_prod (s:=(univ : Finset (Fin q))) (g:=fun _=>d) (fun i _ => cap t ht i)

omit [DecidableEq T] in
theorem pool_degree (slots : Finset T) (links : T→Fin q→Finset (Fin n)) {d D : ℕ}
    (cap : ∀ t∈slots,∀ i,(links t i).card≤d)
    (degreeCap : ∀ i x,(slots.filter (fun t => x∈links t i)).card≤D)
    (i : Fin q) (x : Fin n) : degree (blockPool slots links) {(i,x)}≤D*d^q := by
  let visit := slots.filter (fun t => x∈links t i)
  have sub : (blockPool slots links).filter (fun Q => {(i,x)}⊆Q)⊆blockPool visit links := by
    intro Q hQ
    obtain ⟨contains,face⟩ := mem_filter.mp hQ
    obtain ⟨t,ht,inside⟩ := mem_biUnion.mp contains
    obtain ⟨v,hv,rfl⟩ := mem_image.mp inside
    have eq : v i=x := mem_block.mp (singleton_subset_iff.mp face)
    exact mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨ht,eq ▸ (Fintype.mem_piFinset.mp hv i)⟩,mem_image_of_mem _ hv⟩
  exact (card_le_card sub).trans ((pool_size visit links (fun t h => cap t (mem_filter.mp h).1)).trans
    (Nat.mul_le_mul_right _ (degreeCap i x)))

omit [DecidableEq T] in
/-- Match each part to exactly the same chosen set of slots. This produces
a physical set of transversal blocks with the prescribed singleton degrees. -/
theorem service (slots active : Finset T) (subset : active⊆slots) (links : T→Fin q→Finset (Fin n))
    (targets : Fin q→Finset (Fin n))
    (matchings : ∀ i,∃ f : ↥active≃↥(targets i),∀ t : active,(f t).val∈links t i) :
    ∃ Y⊆blockPool slots links, (∀ Q∈Y,Q∈partite q n q) ∧
      ∀ i x,degree Y {(i,x)}=if x∈targets i then 1 else 0 := by
  choose f follows using matchings
  let tuple (t : active) := fun i => (f i t).val
  let use (t : active) := block (tuple t)
  let Y := (univ : Finset active).image use
  refine ⟨Y,?_,?_,?_⟩
  · intro Q h
    obtain ⟨t,_,rfl⟩ := mem_image.mp h
    exact mem_biUnion.mpr ⟨t,subset t.property,mem_image.mpr
      ⟨tuple t,Fintype.mem_piFinset.mpr (fun i => follows i t),rfl⟩⟩
  · intro Q h
    obtain ⟨t,_,rfl⟩ := mem_image.mp h
    exact block_rank _
  · intro i x
    by_cases hit : x∈targets i
    · let t := (f i).symm ⟨x,hit⟩
      have present : tuple t i=x := congrArg Subtype.val ((f i).apply_symm_apply _)
      have only : Y.filter (fun Q => {(i,x)}⊆Q)={use t} := by
        ext Q
        constructor
        · intro h
          obtain ⟨inside,covered⟩ := mem_filter.mp h
          obtain ⟨j,_,rfl⟩ := mem_image.mp inside
          have eq : tuple j i=x := mem_block.mp (singleton_subset_iff.mp covered)
          have ident := (f i).injective (Subtype.ext (eq.trans present.symm))
          exact mem_singleton.mpr (congrArg use ident)
        · intro h
          obtain rfl := mem_singleton.mp h
          exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),singleton_subset_iff.mpr (mem_block.mpr present)⟩
      simp only [degree,only,card_singleton,ite_eq_left hit]
    · have nil : Y.filter (fun Q => {(i,x)}⊆Q)=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro Q h
        obtain ⟨inside,covered⟩ := mem_filter.mp h
        obtain ⟨t,_,rfl⟩ := mem_image.mp inside
        exact hit ((mem_block.mp (singleton_subset_iff.mp covered)) ▸ (f i t).property)
      simp only [degree,nil,card_empty,ite_eq_right hit]

/-- Actual physical rank-one response from core expansion, for any chosen
equal-size target sets. The pool and both of its degree bounds are fixed
independently of this selection. -/
theorem partite_template_of_expansion (slots core : Finset T) (left : core⊆slots)
    (all fixed : Fin q→Finset (Fin n))
    (links : T→Fin q→Finset (Fin n)) {d D : ℕ} (width : ∀ t∈slots,∀ i,(links t i).card≤d)
    (load : ∀ i x,(slots.filter (fun t => x∈links t i)).card≤D)
    (expandL : ∀ i S,S⊆slots → 2*S.card≤slots.card+1 →
      S.card≤(neighbors (fun t x => x∈links t i) S (fixed i)).card)
    (expandR : ∀ i S,S⊆all i → 2*S.card≤(all i).card+1 →
      S.card≤(neighbors (fun x t => x∈links t i) S core).card) :
    let pool := blockPool slots links
    pool.card≤slots.card*d^q ∧ (∀ i x,degree pool {(i,x)}≤D*d^q) ∧
    ∀ (targets : Fin q→Finset (Fin n)) (k : ℕ),core.card≤k → k≤slots.card →
      (∀ i,fixed i⊆targets i ∧ targets i⊆all i ∧ (targets i).card=k) →
      ∃ Y⊆pool,(∀ Q∈Y,Q∈partite q n q) ∧ ∀ i x,degree Y {(i,x)}=if x∈targets i then 1 else 0 := by
  intro pool
  refine ⟨pool_size slots links width,pool_degree slots links width load,?_⟩
  intro targets k minK maxK incl
  obtain ⟨active,h₁,h₂,size⟩ := exists_subsuperset_card_eq left minK maxK
  apply service slots active h₂ links targets
  intro i
  obtain ⟨small,big,count⟩ := incl i
  apply flexible_matching (fun t x => x∈links t i) core active (fixed i) (targets i) h₁ small (size.trans count.symm)
  · intro S hs bound
    exact expandL i S (hs.trans h₂) (bound.trans (Nat.add_le_add_right (card_le_card h₂) _))
  · intro S hs bound
    exact expandR i S (hs.trans big) (bound.trans (Nat.add_le_add_right (card_le_card big) _))

end DesignThresholds.RankOne
