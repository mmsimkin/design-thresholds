module

public import DesignThresholds.PartiteRootedAbsorber
public import DesignThresholds.PlacementBounds

@[expose] public section

/-! Place bounded rooted partite patterns in a sparse replacement history.
The same assignment supplies the admissible extra faces and both block states. -/
noncomputable section
namespace DesignThresholds.PartiteAbsorber
open Finset RefinedAbsorption Template Replacement
open scoped Classical
variable {q n h N b : ℕ} {O : Finset (Fin q×Fin n)} {J : Finset (Finset (Fin q×Fin n))}

theorem ColoredRooted.compatible (c : ColoredRooted O J (h+1) N b) :
    Compatible univ (fun i=>labelClass n (c.part i)) c.pattern := by
  have colored (e) (he:e∈c.extra) : Rainbow (Sum.elim (fun o : ↥O=>o.val.1) c.part) e := by
    obtain ⟨B,hB,inside⟩ := (Shared.mem_covered _).mp ((Template.decomp_matching c.off).2 ▸ he)
    exact (c.rainbow B (mem_union_left _ hB)).mono (mem_powersetCard.mp inside).1
  apply compatible_parts
  · intro t ht i hi v hv same
    obtain ⟨e,he,rfl⟩ := mem_image.mp ht
    obtain ⟨o,ho,rfl⟩ := mem_map.mp hv
    exact Sum.inl_ne_inr (colored e he (mem_toLeft.mp ho) (mem_toRight.mp hi) same)
  · intro t ht i hi j hj eq
    obtain ⟨e,he,rfl⟩ := mem_image.mp ht
    exact Sum.inr.inj (colored e he (mem_toRight.mp hi) (mem_toRight.mp hj) eq)

private theorem available_part {q n : ℕ} (hq : 2≤q) (pos : 0<n) (i : Fin q) :
    labelClass n i≠univ := by
  let zero : Fin q := ⟨0,by omega⟩
  let one : Fin q := ⟨1,hq⟩
  have alternatives : ∃ j : Fin q,j≠i := by
    by_cases z : i=zero
    · exact ⟨one,fun eq=>by have ev := congrArg Fin.val (eq.trans z); contradiction⟩
    · exact ⟨zero,Ne.symm z⟩
  obtain ⟨j,ne⟩ := alternatives
  intro eq
  have inside : ((j,⟨0,pos⟩) : Fin q×Fin n)∈labelClass n i := eq ▸ mem_univ _
  exact ne (mem_labelClass.mp inside)

/-- In an unused part every one-label extension is transversal, so the
manuscript's per-part missing-extension count controls the placement test. -/
theorem missing_bound {q r n : ℕ} (hq : 2≤q) (np : 0<n) {δ : ℝ}
    (G : Set (Finset (Fin q×Fin n))) (legal : ∀ S∈G,S∈partite q n S.card)
    (missing : ∀ S∈G,S.card+1<r → ∀ i:Fin q,i∉S.image Prod.fst →
      ((Robust.missing G (partite q n) S (Bulk.Partite.part n i)).card:ℝ)≤δ*n)
    (i : Fin q) (S : Finset (Fin q×Fin n)) (sz : S.card+1<r) (live : S∈G)
    (free : labelClass n i=univ ∨ Disjoint (labelClass n i) S) :
    (((labelClass n i).filter (fun x=>x∉S ∧ insert x S∉G)).card:ℝ)≤δ*n := by
  have dis := free.resolve_left (available_part hq np i)
  have fresh : i∉S.image Prod.fst := by
    rintro hi
    obtain ⟨v,hv,eq⟩ := mem_image.mp hi
    exact disjoint_left.mp dis (mem_labelClass.mpr eq) hv
  apply (Nat.cast_le.mpr (card_le_card _)).trans (missing S live sz i fresh)
  intro x hx
  obtain ⟨part,off,bad⟩ := mem_filter.mp hx
  have xi := mem_labelClass.mp part
  have new : x.1∉S.image Prod.fst := xi ▸ fresh
  apply mem_filter.mpr
  refine ⟨?_,off,mem_partite.mpr ⟨card_insert_of_notMem off,?_⟩,bad⟩
  · simpa only [Bulk.Partite.mem_part] using xi
  · rw [image_insert,card_insert_of_notMem new,(mem_partite.mp (legal S live)).2]

/-- All constraints on the next selected placement, with the tests for fresh
incidences and forbidden full faces attached to their actual named row. -/
theorem ColoredRooted.sparse_place {E : Type*} [DecidableEq E] (c : ColoredRooted O J (h+1) N b)
    (G : Set (Finset (Fin q×Fin n))) (forbidden : Finset (Finset (Fin q×Fin n)))
    (face : E→Finset (Fin q×Fin n)) (W : Finset E) {labels width n₀ : ℕ} {B : ℕ→ℝ} {ε δ δ₀ ε₀ M a : ℝ}
    (cal : PlacementCalibration (h+1) (b*2^(h+1)) labels width M a B δ₀ ε₀ n₀)
    (rq : h+1<q) (hn : n₀≤n) (ep : 0<ε) (small : ε≤ε₀) (dp : δ≤δ₀) (ap : 0≤a)
    (space : O.card+N≤labels) (pool : J⊆O.powersetCard (h+1))
    (legal : ∀ S∈G,S∈partite q n S.card) (oldGood : ∀e∈J,Robust.GoodFace G e)
    (missing : ∀ S∈G,S.card<h → ∀ i:Fin q,i∉S.image Prod.fst →
      ((Robust.missing G (partite q n) S (Bulk.Partite.part n i)).card:ℝ)≤δ*n)
    (ban : ∀ C∈G,C.card=h → (degree forbidden C:ℝ)≤(δ+a*ε)*n)
    (sizes : ∀e∈W,(face e).card=h+1)
    (load : ∀ C : Finset (Fin q×Fin n),C.card≤h → ((through face W C).card:ℝ)≤B C.card*ε*(n:ℝ)^(h+1-C.card)) :
    ∃ σ : Fin N→Fin q×Fin n, (∀i,(σ i).1=c.part i) ∧ Function.Injective σ ∧ (∀i,σ i∉O) ∧
      Set.InjOn (Replacement.realize σ) c.pattern ∧ ∀ t∈c.pattern,∀S⊆Replacement.realize σ t,
        (S.card≤h → S∈G ∧ (¬S⊆t.1 → ((through face W S).card:ℝ)<B S.card*ε*(n:ℝ)^(h+1-S.card)/2)) ∧
        (h<S.card → S∉forbidden ∧ S∉W.image face) := by
  have oldsize (t) (ht:t∈c.pattern) : t.1.card≤h := by
    obtain ⟨ar,non,_,_⟩ := c.pattern_rows ht
    have vp := card_pos.mpr non
    unfold arity at ar
    omega
  obtain ⟨σ,parts,inj,new,noeq,pass⟩ := place_bounded c.pattern O univ (fun i=>labelClass n (c.part i))
    face W forbidden (·∈G) cal le_rfl (Nat.le_succ _) hn ep dp ap (by simpa using space)
    (Nat.mul_le_mul_right _ c.pattern_bound) (fun _=>card_labelClass ..) (fun _=>subset_univ _)
    sizes (fun C _=>load C)
    (fun i C _ sz live dis=>missing_bound (r:=h+1) (by omega) (cal.large n hn).1 G legal
      (fun S hs lt=>missing S hs (by omega)) (c.part i) C (by omega) live dis)
    (fun _=>⟨rfl,small,fun C _ sz live=>ban C live sz⟩) (subset_univ _)
    (fun _ ht=>(c.pattern_rows ht).2.2.1) (fun _ ht=>(c.pattern_rows ht).1) oldsize (fun t ht C sub=>by
      obtain ⟨e,he,owner⟩ := (c.pattern_rows ht).2.2.2
      apply oldGood e he
      apply ssubset_of_subset_of_ne (sub.trans owner)
      intro same
      have sz := congrArg card same
      have small := (card_le_card sub).trans (oldsize t ht)
      have es := (mem_powersetCard.mp (pool he)).2
      omega) c.compatible
  exact ⟨σ,fun i=>mem_labelClass.mp (parts i),inj,new,noeq,pass⟩

end DesignThresholds.PartiteAbsorber
