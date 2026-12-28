module

public import DesignThresholds.OrdinaryLink
public import DesignThresholds.PartiteGround

@[expose] public section

/-! Links at a transversal pivot keep all n labels in each unused part. The
fixed-root bijection transfers conditional projections between physical types. -/
noncomputable section
open scoped Classical
namespace DesignThresholds.Precover.Partite
open Finset

structure Pivot (q n j : ℕ) where
  base : Finset (Fin q × Fin n)
  rank : base∈partite q n j

namespace Pivot
variable {q n j : ℕ} (S : Pivot q n j)

def parts := S.base.image Prod.fst
theorem parts_card : S.parts.card=j := (mem_partite.mp S.rank).2

def coord : Fin (q-j) ↪ Fin q :=
  (finCongr (congrArg (q-·) S.parts_card.symm)).toEmbedding.trans (Precover.label S.parts)

theorem coord_unused (i : Fin (q-j)) : S.coord i∉S.parts := Precover.label_not_mem _ _
theorem coord_range {i : Fin q} (outside : i∉S.parts) : ∃ k,S.coord k=i := by
  obtain ⟨v,tag⟩ := Precover.label_range S.parts i outside
  exact ⟨(finCongr (congrArg (q-·) S.parts_card.symm)).symm v,by simp [coord,tag]⟩

def vertex : Fin (q-j)×Fin n ↪ Fin q×Fin n := S.coord.prodMap (Function.Embedding.refl _)
theorem vertex_off (v : Fin (q-j)×Fin n) : S.vertex v∉S.base :=
  fun h => S.coord_unused v.1 (mem_image_of_mem Prod.fst h)

def lift (I : Finset (Fin (q-j)×Fin n)) := S.base∪I.map S.vertex
def liftType (A : Finset (Fin (q-j))) := S.parts∪A.map S.coord

theorem lift_type (I : Finset (Fin (q-j)×Fin n)) : (S.lift I).image Prod.fst=S.liftType (I.image Prod.fst) := by
  rw [lift,liftType,image_union,map_eq_image,map_eq_image,image_image,image_image]
  rfl

theorem lift_card (I : Finset (Fin (q-j)×Fin n)) : (S.lift I).card=j+I.card := by
  rw [lift,card_union_of_disjoint,card_map,(mem_partite.mp S.rank).1]
  apply disjoint_left.mpr
  rintro _ old hv
  obtain ⟨v,_,rfl⟩ := mem_map.mp hv
  exact S.vertex_off v old

theorem liftType_card (A : Finset (Fin (q-j))) : (S.liftType A).card=j+A.card := by
  rw [liftType,card_union_of_disjoint,card_map,parts_card]
  apply disjoint_left.mpr
  rintro _ old hp
  obtain ⟨v,_,rfl⟩ := mem_map.mp hp
  exact S.coord_unused v old

theorem lift_transversal {k : ℕ} {I : Finset (Fin (q-j)×Fin n)} :
    S.lift I∈partite q n (j+k) ↔ I∈partite (q-j) n k := by
  simp only [mem_partite,lift_card,lift_type,liftType_card,Nat.add_right_inj]

theorem lift_subset {I J : Finset (Fin (q-j)×Fin n)} : S.lift I⊆S.lift J ↔ I⊆J := by
  constructor
  · intro h x hx
    rcases mem_union.mp (h (mem_union_right S.base (mem_map.mpr ⟨x,hx,rfl⟩))) with bad|ok
    · exact (S.vertex_off x bad).elim
    · exact (mem_map' _).mp ok
  · exact fun h => union_subset_union_right (map_subset_map.mpr h)

theorem liftType_subset {I J : Finset (Fin (q-j))} : S.liftType I⊆S.liftType J ↔ I⊆J := by
  constructor
  · intro h x hx
    rcases mem_union.mp (h (mem_union_right S.parts (mem_map.mpr ⟨x,hx,rfl⟩))) with bad|ok
    · exact (S.coord_unused x bad).elim
    · exact (mem_map' _).mp ok
  · exact fun h => union_subset_union_right (map_subset_map.mpr h)

def embedding : Finset (Fin (q-j)×Fin n) ↪ Finset (Fin q×Fin n) :=
  ⟨S.lift,fun _ _ h => Subset.antisymm (S.lift_subset.mp h.subset) (S.lift_subset.mp h.symm.subset)⟩

theorem exists_lift {k : ℕ} {E : Finset (Fin q×Fin n)} (legal : E∈partite q n k) (base : S.base⊆E) :
    ∃ I,S.lift I=E := by
  let I := E.preimage S.vertex S.vertex.injective.injOn
  have inj := injOn_of_card_image_eq ((mem_partite.mp legal).2.trans (mem_partite.mp legal).1.symm)
  refine ⟨I,Subset.antisymm (union_subset base ?_) ?_⟩
  · rintro v hv
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
    exact mem_preimage.mp hx
  · intro v hv
    by_cases old : v∈S.base
    · exact mem_union_left _ old
    · have out : v.1∉S.parts := by
        rintro h
        obtain ⟨u,hu,eq⟩ := mem_image.mp h
        exact old (inj (base hu) hv eq ▸ hu)
      obtain ⟨i,eq⟩ := S.coord_range out
      have same : S.vertex (i,v.2)=v := Prod.ext eq rfl
      exact mem_union_right _ (mem_map.mpr ⟨(i,v.2),mem_preimage.mpr (same.symm ▸ hv),same⟩)

theorem star_map (k : ℕ) (I : Finset (Fin (q-j)×Fin n)) :
    (star (partite (q-j) n k) I).map S.embedding=star (partite q n (j+k)) (S.lift I) := by
  ext E
  constructor
  · intro mem
    obtain ⟨J,hJ,rfl⟩ := mem_map.mp mem
    obtain ⟨legal,sub⟩ := mem_filter.mp hJ
    exact mem_filter.mpr ⟨S.lift_transversal.mpr legal,S.lift_subset.mpr sub⟩
  · intro mem
    obtain ⟨legal,sub⟩ := mem_filter.mp mem
    obtain ⟨J,rfl⟩ := S.exists_lift legal (subset_union_left.trans sub)
    exact mem_map.mpr ⟨J,mem_filter.mpr ⟨S.lift_transversal.mp legal,S.lift_subset.mp sub⟩,rfl⟩

theorem projection_map (m : Finset (Fin q×Fin n)→ℕ) (A : Finset (Fin (q-j)))
    (I : Finset (Fin (q-j)×Fin n)) :
    Robust.projection (fun e => m (S.lift e)) A I=Robust.projection m (S.liftType A) (S.lift I) := by
  let pool := star ((partite (q-j) n A.card).filter (fun t => t.image Prod.fst=A)) I
  have h : pool.map S.embedding =
      star ((partite q n (S.liftType A).card).filter (fun t => t.image Prod.fst=S.liftType A)) (S.lift I) := by
    rw [liftType_card]
    ext E
    constructor
    · intro mem
      obtain ⟨J,ok,rfl⟩ := mem_map.mp mem
      obtain ⟨typed,sub⟩ := mem_filter.mp ok
      obtain ⟨legal,type⟩ := mem_filter.mp typed
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨S.lift_transversal.mpr legal,(S.lift_type J).trans (congrArg _ type)⟩,
        S.lift_subset.mpr sub⟩
    · intro mem
      obtain ⟨typed,sub⟩ := mem_filter.mp mem
      obtain ⟨legal,type⟩ := mem_filter.mp typed
      obtain ⟨J,rfl⟩ := S.exists_lift legal (subset_union_left.trans sub)
      rw [lift_type] at type
      have eq := Subset.antisymm (S.liftType_subset.mp type.subset) (S.liftType_subset.mp type.symm.subset)
      exact mem_map.mpr ⟨J,mem_filter.mpr ⟨mem_filter.mpr ⟨S.lift_transversal.mp legal,eq⟩,S.lift_subset.mp sub⟩,rfl⟩
  rw [Robust.projection,Robust.projection,←h,sum_map]
  rfl

theorem balanced_link {r : ℕ} (sr : j≤r) {m : Finset (Fin q×Fin n)→ℕ} (hm : Robust.Balanced q r n m) :
    Robust.Balanced (q-j) (r-j) n (fun e => m (S.lift e)) := by
  intro i hi I ir A ar B br ia ib
  have ht (T : Finset (Fin (q-j))) (legal : T∈ordinary (q-j) (r-j)) : S.liftType T∈ordinary q r := by
    rw [mem_ordinary,liftType_card,mem_ordinary.mp legal];omega
  rw [projection_map,projection_map]
  apply hm (j+i) (by omega) _ (S.lift_transversal.mpr ir) _ (ht A ar) _ (ht B br)
  · rw [lift_type];exact S.liftType_subset.mpr ia
  · rw [lift_type];exact S.liftType_subset.mpr ib

end Pivot
end DesignThresholds.Precover.Partite
