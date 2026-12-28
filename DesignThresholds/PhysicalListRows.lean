module

public import DesignThresholds.TypeProjection
public import DesignThresholds.PartiteProjection

@[expose] public section

/-! A word restricted to one face type is one physical transversal face.
Marginal sums count every physical extension once, including on the empty
set of parts. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset Switch
open scoped Classical
variable {q n : ℕ} [NeZero n]
local notation "Face" => Finset (Fin q×Fin n)

def cell (I : Finset (Fin q)) (u : I→Fin n) := graph I (full I u)

theorem cell_mem {I : Finset (Fin q)} {u : I→Fin n} {i : Fin q} {v : Fin n} :
    (i,v)∈cell I u ↔ ∃ h : i∈I,u ⟨i,h⟩=v := by
  simp only [cell,mem_graph]
  exact ⟨fun ⟨h,e⟩ => ⟨h,(full_eq I u ⟨i,h⟩).symm.trans e⟩,
    fun ⟨h,e⟩ => ⟨h,(full_eq I u ⟨i,h⟩).trans e⟩⟩

def cellMap (I : Finset (Fin q)) : (I→Fin n)↪Face where
  toFun := cell I
  inj' u v h := by
    funext i
    have e := (Bulk.Partite.graph_eq_iff ..).mp h i.val i.property
    exact (full_eq I u i).symm.trans (e.trans (full_eq I v i))

theorem cell_graph (I : Finset (Fin q)) (x : Fin q→Fin n) : cell I (fun a => x a.val)=graph I x :=
  (Bulk.Partite.graph_eq_iff ..).mpr (fun i hi => full_eq I _ ⟨i,hi⟩)

theorem cell_exists (S : Face) {r : ℕ} (legal : S∈partite q n r)
    (I : Finset (Fin q)) (parts : S.image Prod.fst=I) : ∃ u : I→Fin n,cell I u=S := by
  obtain ⟨J,_,x,rfl⟩ := transversal_iff_graph.mp (mem_partite.mp legal)
  have same : J=I := (graph_parts J x).symm.trans parts
  rw [←same];exact ⟨_,cell_graph J x⟩

theorem cell_subset {I J : Finset (Fin q)} (h : I⊆J) (u : I→Fin n) (v : J→Fin n) :
    cell I u⊆cell J v ↔ restrict h v=u := by
  constructor
  · intro sub;funext i
    obtain ⟨_,en⟩ := cell_mem.mp (sub (cell_mem.mpr ⟨i.property,rfl⟩ : (i.val,u i)∈cell I u))
    exact en
  · intro eq x hx
    obtain ⟨i,v'⟩ := x
    obtain ⟨hi,rfl⟩ := cell_mem.mp hx
    exact cell_mem.mpr ⟨h hi,congrFun eq ⟨i,hi⟩⟩

set_option maxHeartbeats 700000 in
theorem physical_marginal {R : Type*} [AddCommMonoid R] {I J : Finset (Fin q)} (h : I⊆J)
    (w : Face→R) (u : I→Fin n) :
    marginal h (fun a => w (cell J a)) u=∑ e∈Bulk.Partite.typedPool J (cell I u),w e := by
  let T := univ.filter (fun v : J→Fin n => restrict h v=u)
  have bij : T.map (cellMap J)=Bulk.Partite.typedPool J (cell I u) := by
    ext e
    constructor
    · intro he;obtain ⟨v,hv,rfl⟩ := mem_map.mp he
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨Bulk.Partite.graph_legal ..,graph_parts ..⟩,(cell_subset h u v).mpr (mem_filter.mp hv).2⟩
    · intro he
      obtain ⟨ht,contains⟩ := mem_filter.mp he
      obtain ⟨leg,parts⟩ := mem_filter.mp ht
      obtain ⟨v,hv⟩ : ∃ v : J→Fin n,cell J v=e := cell_exists e leg J parts
      refine mem_map.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,(cell_subset h u v).mp (hv ▸ contains)⟩,hv⟩
  rw [←bij,sum_map]
  unfold marginal
  apply sum_congr _ (fun _ _ => rfl)
  ext v;simp [T]

theorem physical_compatible {r : ℕ} (w : Face→ℕ) (balanced : Robust.Balanced q r n w) :
    Compatible r (fun I v => (w (cell I v):ℤ)) := by
  intro I J hi hj K ki kj u
  have k := card_le_card ki
  by_cases small : K.card<r
  · rw [physical_marginal ki (fun e => (w e:ℤ)) u,physical_marginal kj (fun e => (w e:ℤ)) u]
    have eq := balanced K.card small (cell K u) (Bulk.Partite.graph_legal ..) I (mem_ordinary.mpr hi) J (mem_ordinary.mpr hj)
      (by simpa only [cell,graph_parts] using ki) (by simpa only [cell,graph_parts] using kj)
    exact_mod_cast eq
  · have i : K=I := eq_of_subset_of_card_le ki (by omega)
    have j : K=J := eq_of_subset_of_card_le kj (by omega)
    subst I;subst J;rfl

end DesignThresholds.PartiteList
