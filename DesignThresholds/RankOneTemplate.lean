module

public import DesignThresholds.RankOneCore
public import DesignThresholds.RankOneMatching
public import DesignThresholds.Robust
public import RefinedAbsorption.Basic

@[expose] public section

/-! Appendix A at rank one on arbitrary prescribed singleton reservoirs.
All allowed blocks have their entire boundary in the fixed and original
sets. The one graph and physical pool serve all balanced choices. -/
noncomputable section
namespace DesignThresholds.RankOne
open Finset
open scoped Classical
variable {q n m : ℕ}

private theorem neighbor_mem {U W : Type*} [DecidableEq U] [DecidableEq W] {relation : U→W→Prop}
    {S : Finset U} {T : Finset W} {w : W} :
    w∈neighbors relation S T ↔ w∈T ∧ ∃ u∈S,relation u w := mem_filter

private theorem embed_flexible (C : Finset (Fin (3*m))) (core : C.card=2*m) (space : 3*m≤n)
    (guest : Finset (Fin n)) (size : guest.card≤ m) :
    ∃ e : Fin (3*m) ↪ Fin n, guest⊆((univ \ C).map e) := by
  let g := Fin.castLEEmb space
  let opt := (univ \ C).map g
  have nopt : opt.card=m := by simp [opt,card_sdiff_of_subset (subset_univ C),core];omega
  obtain ⟨U,all,_,ueq⟩ := exists_subsuperset_card_eq (subset_univ guest) size (by simp;omega : m≤(univ : Finset (Fin n)).card)
  let f := Fintype.equivOfCardEq (α:=↥opt) (β:=↥U) (by simpa using nopt.trans ueq.symm)
  let π := f.extendSubtype
  have maps : opt.map π.toEmbedding=U := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hv
      exact f.extendSubtype_mem u hu
    · simp only [card_map,ueq,nopt];rfl
  refine ⟨g.trans π.toEmbedding,?_⟩
  rwa [←map_map,show (univ \ C).map g=opt from rfl,maps]

private theorem preimage_map {U V : Type*} [Fintype U] [DecidableEq V] (e : U ↪ V) (S : Finset V)
    (sub : S⊆univ.map e) : (univ.filter (fun v => e v∈S)).map e=S := by
  ext x
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_map.mp h
    exact (mem_filter.mp hv).2
  · intro h
    obtain ⟨v,_,rfl⟩ := mem_map.mp (sub h)
    exact mem_map.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

/-- Bounds for arbitrary unequal guest sets, with m at least the largest
guest size. Activation requires the same number of selected guests in each
part. All total and singleton loads are independent of the activation. -/
theorem physical_template (large : 2≤ m) (space : 3*m≤n) (guest : Fin q→Finset (Fin n))
    (size : ∀ i,(guest i).card≤ m) :
    ∃ fixed : Fin q→Finset (Fin n), ∃ P : Finset (Finset (Fin q×Fin n)),
      (∀ i,(fixed i).card=2*m ∧ Disjoint (fixed i) (guest i)) ∧
      P.card≤3*m*160^q ∧ (∀ i x,degree P {(i,x)}≤160*160^q) ∧
      (∀ Q∈P,Q∈partite q n q ∧ ∀ v∈Q,v.2∈fixed v.1 ∪ guest v.1) ∧
      ∀ L : Fin q→Finset (Fin n),∀ k : ℕ,(∀ i,L i⊆guest i ∧ (L i).card=k) → k≤ m →
        ∃ Y⊆P,∀ i x,degree Y {(i,x)}=if x∈fixed i∪L i then 1 else 0 := by
  let V := Fin (3*m)
  obtain ⟨C,_,cc⟩ := exists_subset_card_eq (s:=(univ : Finset V)) (n:=2*m) (by simp [V];omega)
  obtain ⟨edges,symm,cap,expands⟩ := flexible_core large (V:=V) (by simp [V]) C cc
  choose e opt using fun i => embed_flexible C cc space (guest i) (size i)
  let fixed i := C.map (e i)
  let all i := fixed i∪guest i
  let hood (t : V) := univ.filter (edges t)
  let links (t : V) (i : Fin q) := ((hood t).map (e i))∩all i
  have free (i) : Disjoint (fixed i) (guest i) := by
    apply disjoint_left.mpr
    intro x hc hv
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hc
    obtain ⟨w,hw,eq⟩ := mem_map.mp (opt i hv)
    exact (mem_sdiff.mp hw).2 ((e i).injective eq ▸ hu)
  have owned (i) : all i ⊆ univ.map (e i) :=
    union_subset (map_subset_map.mpr (subset_univ _)) ((opt i).trans (map_subset_map.mpr sdiff_subset))
  have sizeAll (i) : (all i).card≤3*m := (card_union_le ..).trans (by
    simp only [fixed,card_map,cc];have := size i;omega)
  have width (t : V) (i) : (links t i).card≤160 := by
    calc _ ≤ ((hood t).map (e i)).card := card_le_card inter_subset_left
         _ = (hood t).card := card_map ..
         _ ≤ _ := cap t
  have load (i) (x : Fin n) : (univ.filter (fun t => x∈links t i)).card≤160 := by
    by_cases mem : x∈univ.map (e i)
    · obtain ⟨u,_,rfl⟩ := mem_map.mp mem
      apply (card_le_card (t:=hood u) _).trans (cap u)
      intro t ht
      obtain ⟨v,hv,eq⟩ := mem_map.mp (mem_inter.mp (mem_filter.mp ht).2).1
      obtain rfl := (e i).injective eq
      exact mem_filter.mpr ⟨mem_univ _,symm (mem_filter.mp hv).2⟩
    · have nil : univ.filter (fun t => x∈links t i)=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        exact mem (owned i (mem_inter.mp (mem_filter.mp ht).2).2)
      simp [nil]
  have forwards (i) (S : Finset V) (_ : S⊆univ) (small : 2*S.card≤(univ : Finset V).card+1) :
      S.card≤(neighbors (fun t x => x∈links t i) S (fixed i)).card := by
    let coreNbr := C.filter (fun w => ∃ v∈S,edges v w)
    have sub : coreNbr.map (e i)⊆neighbors (fun t x => x∈links t i) S (fixed i) := by
      intro x hx
      obtain ⟨w,hw,rfl⟩ := mem_map.mp hx
      obtain ⟨hc,v,hv,edge⟩ := mem_filter.mp hw
      have infixed : e i w∈fixed i := mem_map.mpr ⟨w,hc,rfl⟩
      exact neighbor_mem.mpr ⟨infixed,v,hv,mem_inter.mpr ⟨mem_map.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,edge⟩,rfl⟩,
        mem_union_left _ infixed⟩⟩
    have a := expands S (by simpa [V] using small)
    have bound := card_le_card sub
    rw [card_map] at bound
    apply le_trans a
    convert bound using 2
    exact filter_congr_decidable ..
  have backwards (i) (S : Finset (Fin n)) (incl : S⊆all i) (small : 2*S.card≤(all i).card+1) :
      S.card≤(neighbors (fun x t => x∈links t i) S C).card := by
    let J := univ.filter (fun t => e i t∈S)
    have mapJ : J.map (e i)=S := preimage_map _ _ (incl.trans (owned i))
    have jc : J.card=S.card := by simpa using congrArg Finset.card mapJ
    have a := expands J (by rw [jc];exact small.trans (Nat.add_le_add_right (sizeAll i) _))
    have sub : C.filter (fun w => ∃ v∈J,edges v w)⊆neighbors (fun x t => x∈links t i) S C := by
      intro w hw
      obtain ⟨hc,v,hv,edge⟩ := mem_filter.mp hw
      have ins : e i v∈S := (mem_filter.mp hv).2
      exact neighbor_mem.mpr ⟨hc,e i v,ins,mem_inter.mpr ⟨mem_map.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,symm edge⟩,rfl⟩,incl ins⟩⟩
    rw [←jc]
    apply a.trans
    convert card_le_card sub using 2
    exact filter_congr_decidable ..
  obtain ⟨total,degree,serve⟩ := partite_template_of_expansion univ C (subset_univ C) all fixed links
    (fun t _ => width t) load forwards backwards
  let P := blockPool univ links
  refine ⟨fixed,P,fun i => ⟨by simp [fixed,cc],free i⟩,by simpa only [P,V,card_univ,Fintype.card_fin] using total,degree,?_,?_⟩
  · intro Q hQ
    obtain ⟨t,_,member⟩ := mem_biUnion.mp hQ
    obtain ⟨v,valid,rfl⟩ := mem_image.mp member
    refine ⟨block_rank v,?_⟩
    rintro ⟨i,x⟩ inc
    rw [←mem_block.mp inc]
    exact (mem_inter.mp (Fintype.mem_piFinset.mp valid i)).2
  · intro L k supported upper
    have use := serve (fun i => fixed i∪L i) (2*m+k) (by omega) (by simp [V];omega) (fun i =>
      ⟨subset_union_left,union_subset_union Subset.rfl (supported i).1,by
        rw [card_union_of_disjoint ((free i).mono_right (supported i).1),(supported i).2]
        simp [fixed,cc]⟩)
    obtain ⟨Y,sub,_,serveAll⟩ := use
    exact ⟨Y,sub,serveAll⟩

end DesignThresholds.RankOne

namespace DesignThresholds.RankOne
noncomputable section
open Finset Filter
open scoped Classical
variable {q n : ℕ}

def singletonLabel (i : Fin q) : Fin n ↪ Finset (Fin q×Fin n) :=
  ⟨fun x => {(i,x)},fun _ _ same => congrArg Prod.snd (singleton_inj.mp same)⟩

def labels (J : Finset (Finset (Fin q×Fin n))) (i : Fin q) :=
  univ.filter (fun v => singletonLabel i v∈J)

def asFaces (fixed : Fin q→Finset (Fin n)) := univ.biUnion (fun i => (fixed i).map (singletonLabel i))

theorem singleton_mem (i : Fin q) (x : Fin n) (fixed : Fin q→Finset (Fin n)) :
    singletonLabel i x∈asFaces fixed ↔ x∈fixed i := by
  constructor
  · intro h
    obtain ⟨j,_,inside⟩ := mem_biUnion.mp h
    obtain ⟨u,hfix,id⟩ := mem_map.mp inside
    obtain eq : (j,u)=(i,x) := singleton_inj.mp id
    cases eq;exact hfix
  · exact fun h => mem_biUnion.mpr ⟨i,mem_univ _,mem_map.mpr ⟨x,h,rfl⟩⟩

theorem labels_small (J : Finset (Finset (Fin q×Fin n))) (i : Fin q) : (labels J i).card≤J.card := by
  have sub : (labels J i).map (singletonLabel i)⊆J := by
    intro f hf
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hf
    exact (mem_filter.mp hv).2
  simpa only [card_map] using card_le_card sub

theorem rank_one_projection (J : Finset (Finset (Fin q×Fin n))) (i : Fin q) :
    Robust.projection (fun f => if f∈J then 1 else 0) {i} ∅=(labels J i).card := by
  let B := (partite q n 1).filter (fun t => t.image Prod.fst={i})
  have setEq : B=univ.map (singletonLabel i) := by
    ext f
    constructor
    · intro hf
      obtain ⟨rank,part⟩ := mem_filter.mp hf
      obtain ⟨⟨j,x⟩,rfl⟩ := card_eq_one.mp (mem_partite.mp rank).1
      have eq : j=i := by simpa using part
      subst j
      exact mem_map.mpr ⟨x,mem_univ _,rfl⟩
    · intro hf
      obtain ⟨x,_,rfl⟩ := mem_map.mp hf
      change {(i,x)} ∈ B
      simp [B]
  change (∑ e∈star B ∅,if e∈J then 1 else 0)=_
  rw [show star B ∅=B by simp [star],setEq,sum_map]
  simp [labels]

/-- A uniform finite form of the rank-one partite template. The physical
candidate set is shared by every balanced L. Its number of blocks and
extra vertices are linear in max(2,|X|), and its singleton load is constant. -/
theorem rank_one_template {q n : ℕ} (hq : 0<q) (X : Finset (Finset (Fin q×Fin n)))
    (rank : X⊆partite q n 1) (space : 3*(max 2 X.card)≤n) :
    ∃ A P : Finset (Finset (Fin q×Fin n)), A∪X⊆partite q n 1 ∧ Disjoint A X ∧
      A.card≤q*(2*(max 2 X.card)) ∧ P.card≤3*(max 2 X.card)*160^q ∧ P⊆partite q n q ∧
      (∀ Q∈P,Q.powersetCard 1⊆A∪X) ∧ (∀ f∈partite q n 1,degree P f≤160*160^q) ∧
      ∀ L⊆X,Robust.Balanced q 1 n (fun f => if f∈L then 1 else 0) →
        ∃ Y⊆P,∀ f∈partite q n 1,degree Y f=if f∈A∪L then 1 else 0 := by
  let m := max 2 X.card
  have fits (i : Fin q) : (labels X i).card≤ m := (labels_small X i).trans (le_max_right ..)
  obtain ⟨fixed,P,shape,cardP,load,support,serve⟩ := physical_template (le_max_left .. : 2≤ m) space (labels X) fits
  let A := asFaces fixed
  have singleton {f : Finset (Fin q×Fin n)} (h : f∈A) : ∃ i x,f=singletonLabel i x ∧ x∈fixed i := by
    obtain ⟨i,_,inside⟩ := mem_biUnion.mp h
    obtain ⟨x,hx,rfl⟩ := mem_map.mp inside
    exact ⟨i,x,rfl,hx⟩
  have acap := card_biUnion_le_card_mul (univ : Finset (Fin q)) (fun i => (fixed i).map (singletonLabel i))
    (2*m) (fun i _ => by rw [card_map,(shape i).1])
  refine ⟨A,P,?_,?_,by simpa only [A,asFaces,m,card_univ,Fintype.card_fin] using acap,cardP,fun _ h => (support _ h).1,?_,?_,?_⟩
  · apply union_subset _ rank
    intro f hf
    obtain ⟨i,x,rfl,_⟩ := singleton hf
    change {(i,x)} ∈ partite q n 1
    simp
  · apply disjoint_left.mpr
    intro f hA hX
    obtain ⟨i,x,rfl,inA⟩ := singleton hA
    exact disjoint_left.mp (shape i).2 inA (mem_filter.mpr ⟨mem_univ _,hX⟩)
  · intro Q hQ f hf
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp hf
    obtain ⟨⟨i,x⟩,rfl⟩ := card_eq_one.mp sz
    rcases mem_union.mp ((support _ hQ).2 _ (singleton_subset_iff.mp sub)) with present|old
    · exact mem_union_left _ ((singleton_mem i x fixed).mpr present)
    · exact mem_union_right _ (mem_filter.mp old).2
  · intro f hf
    obtain ⟨⟨i,x⟩,rfl⟩ := card_eq_one.mp (mem_partite.mp hf).1
    exact load i x
  · intro L sub balanced
    let j : Fin q := ⟨0,hq⟩
    let k := (labels L j).card
    have same (i : Fin q) : (labels L i).card=k := by
      let eq := balanced 0 (by decide) ∅ (by simp) {i} (by simp) {j} (by simp) (by simp) (by simp)
      simpa only [rank_one_projection] using eq
    have small (i : Fin q) : labels L i⊆labels X i := fun v hv => mem_filter.mpr ⟨mem_univ _,sub (mem_filter.mp hv).2⟩
    obtain ⟨Y,found,complete⟩ := serve (labels L) k (fun i => ⟨small i,same i⟩) ((card_le_card (small j)).trans (fits j))
    refine ⟨Y,found,?_⟩
    intro f hf
    obtain ⟨⟨i,x⟩,rfl⟩ := card_eq_one.mp (mem_partite.mp hf).1
    have fmem : {(i,x)}∈A ↔ x∈fixed i := singleton_mem i x fixed
    have lmem : x∈labels L i ↔ {(i,x)}∈L := by
      change x∈labels L i ↔ singletonLabel i x∈L
      simp [labels]
    simpa only [mem_union,fmem,lmem] using complete i x

end
end DesignThresholds.RankOne

namespace DesignThresholds.RankOne
noncomputable section
open Finset Filter
open scoped Classical

/-- Proposition A at rank one for every number of parts. Both ridge
loads are totals because the unique ridge is the empty set. The single
candidate finset is supported on A∪X and realizes all balanced leftovers. -/
theorem partite_rank_one_template (q : ℕ) (hq : 0<q) :
    ∃ B : ℕ,∀ η : ℝ,0<η → ∃ ε : ℝ,0<ε ∧ ∀ᶠ n : ℕ in atTop,
    ∀ X : Finset (Finset (Fin q×Fin n)),X⊆partite q n 1 → (degree X ∅:ℝ)≤ε*n →
      ∃ A P : Finset (Finset (Fin q×Fin n)),A∪X⊆partite q n 1 ∧ Disjoint A X ∧
      (degree A ∅:ℝ)≤η*n ∧ (degree P ∅:ℝ)≤η*n ∧ P⊆partite q n q ∧
      (∀ Q∈P,Q.powersetCard 1⊆A∪X) ∧ (∀ f∈partite q n 1,degree P f≤B) ∧
      ∀ L⊆X,Robust.Balanced q 1 n (fun f => if f∈L then 1 else 0) →
        ∃ Y⊆P,RefinedAbsorption.IsDecomposition q 1 (A∪L) Y := by
  refine ⟨160*160^q,?_⟩
  intro η hp
  let C := 2*(q:ℝ)+3*160^q
  have cp : 0<C := by dsimp only [C];positivity
  let ε := min (1/3) (η/C)
  have ep : 0<ε := lt_min (by norm_num) (div_pos hp cp)
  have unit : 3*ε≤1 := by linarith only [min_le_left (1/3:ℝ) (η/C)]
  have room : C*ε≤η := by
    rw [mul_comm]
    exact (le_div_iff₀ cp).mp (min_le_right ..)
  refine ⟨ε,ep,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2/ε)] with n large
  intro X rank sparse
  simp only [degree,empty_subset,filter_true] at sparse ⊢
  have cap : ((max 2 X.card:ℕ):ℝ)≤ε*n := by
    rw [Nat.cast_max,Nat.cast_ofNat]
    exact max_le ((div_le_iff₀ ep).mp large |>.trans_eq (mul_comm ..)) sparse
  have space : 3*(max 2 X.card)≤n := by
    have le : 3*((max 2 X.card:ℕ):ℝ)≤(n:ℝ) := calc
      _ ≤ 3*(ε*n) := mul_le_mul_of_nonneg_left cap (by norm_num)
      _ = (3*ε)*n := (mul_assoc ..).symm
      _ ≤ n := by simpa only [one_mul] using mul_le_mul_of_nonneg_right unit (Nat.cast_nonneg n)
    exact_mod_cast le
  obtain ⟨A,P,both,dis,ca,cb,legal,support,cost,serve⟩ := rank_one_template hq X rank space
  have bound : C*(max 2 X.card:ℕ)≤η*n := (mul_le_mul_of_nonneg_left cap cp.le).trans
    (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right room (Nat.cast_nonneg n))
  refine ⟨A,P,both,dis,?_,?_,legal,support,cost,?_⟩
  · have num : (A.card:ℝ)≤(2*(q:ℝ))*(max 2 X.card:ℕ) := by
      exact (Nat.cast_le (α:=ℝ).mpr ca).trans_eq (by push_cast;ring)
    exact num.trans ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity) : 2*(q:ℝ)≤C) (Nat.cast_nonneg _)).trans bound)
  · have num : (P.card:ℝ)≤(3*(160:ℝ)^q)*(max 2 X.card:ℕ) :=
      (Nat.cast_le (α:=ℝ).mpr cb).trans_eq (by push_cast;ring)
    exact num.trans ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity) : 3*(160:ℝ)^q≤C) (Nat.cast_nonneg _)).trans bound)
  · intro L inside good
    obtain ⟨Y,sub,ok⟩ := serve L inside good
    refine ⟨Y,sub,fun f hf => (mem_partite.mp (both ((union_subset_union Subset.rfl inside) hf))).1,
      fun Q hQ => (mem_partite.mp (legal (sub hQ))).1,?_⟩
    intro f hf
    obtain ⟨⟨i,v⟩,rfl⟩ := card_eq_one.mp hf
    exact ok _ (by simp)

end
end DesignThresholds.RankOne
