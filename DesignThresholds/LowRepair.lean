module

public import DesignThresholds.RankedPrefix
public import DesignThresholds.PhysicalSeparation
public import DesignThresholds.Demand

@[expose] public section

/-! The first λ available blocks on the exposed stars. The chosen family
is determined there; coverage in a subsequent prefix is a consequence
of rank comparisons and the minimum-degree test. -/
noncomputable section
namespace DesignThresholds.Process
open Finset Bulk
open scoped Classical
variable {V : Type} [DecidableEq V]

structure LowRepair (Q F L : Finset (Finset V)) (lam : ℕ) where
  blocks : Finset (Finset V)
  host : blocks⊆Q
  low : L⊆F
  fills : ∀e∈L,degree blocks e=lam
  sides : ∀e∈F,e∉L → degree blocks e≤1
  touches : ∀B∈blocks,∃e∈L,e⊆B
  small : blocks.card≤L.card*lam

namespace LowRepair
variable {Q F L : Finset (Finset V)} {lam r : ℕ}

def residual (R : LowRepair Q F L lam) : Finset V→ℕ := fun e=>Robust.fullDemand F lam e-degree R.blocks e

theorem zero (R : LowRepair Q F L lam) {e} (he : e∈L) : R.residual e=0 := by
  simp [residual,Robust.fullDemand,R.low he,R.fills e he]

theorem fits (R : LowRepair Q F L lam) (lp : 1≤lam) (e) (he : e∈F) :
    degree R.blocks e≤Robust.fullDemand F lam e := by
  simp only [Robust.fullDemand,ite_eq_left he]
  by_cases l : e∈L
  · exact (R.fills e l).le
  · exact (R.sides e he l).trans lp

theorem projected_degree (Y : Finset Q) {e : Finset V} (er : e.card=r) :
    degree (Y.map (Function.Embedding.subtype _)) e=(Y∩Product.star (blockFaces Q r) e).card := by
  unfold degree
  rw [←card_map (f:=Function.Embedding.subtype (fun t=>t∈Q)) (s:=Y∩Product.star (blockFaces Q r) e)]
  congr 1
  ext B
  simp [Product.star,blockFaces,mem_powersetCard,er,and_comm]

theorem build (Q F L : Finset (Finset V)) (r lam : ℕ) (shape : ∀e∈F,e.card=r) (low : L⊆F)
    (late : Finset Q) (rank : Q→ℕ) (injective : Function.Injective rank)
    (enough : ∀e∈L,lam≤(late∩Product.star (blockFaces Q r) e).card)
    (path : ¬LowPath (blockFaces Q r) F late (·∈L))
    (overlap : ¬LowOverlap (blockFaces Q r) F late (·∈L)) :
    ∃ R : LowRepair Q F L lam,
      R.blocks ⊆ late.map (Function.Embedding.subtype _) ∧
      ∀ A : Finset Q, (∀e∈L,lam≤(A∩Product.star (blockFaces Q r) e).card) →
        (∀e∈L,∀i∈late∩Product.star (blockFaces Q r) e,∀j∈A∩Product.star (blockFaces Q r) e,
          i∉A → j∈late ∧ rank j<rank i) →
        R.blocks⊆A.map (Function.Embedding.subtype _) := by
  let bd := blockFaces Q r
  let S (e : Finset V) := late∩Product.star bd e
  choose T sub count precedes using fun (e : ↥L)=>first_subset (S e.val) (enough e.val e.property) rank injective.injOn
  let Y := univ.biUnion T
  let blocks := Y.map (Function.Embedding.subtype _)
  have hit (i : Q) (hi : i∈Y) : ∃e : ↥L,i∈T e := by simpa [Y] using hi
  have on (i : Q) (hi : i∈Y) : i∈late ∧ ∃e∈F,e∈L ∧ e∈bd i := by
    obtain ⟨e,h⟩ := hit i hi
    obtain ⟨lateI,cover⟩ := mem_inter.mp (sub e h)
    exact ⟨lateI,e.val,low e.property,e.property,(mem_filter.mp cover).2⟩
  have noPair (e f : ↥L) (i : Q) (hl : i∈late) (ei : e.val∈bd i) (fi : f.val∈bd i) : e=f := by
    by_contra ne
    exact path ⟨e.val,low e.property,f.val,low f.property,(fun eq=>ne (Subtype.ext eq)),e.property,f.property,
      e.val,Or.inl rfl,Or.inr ⟨i,hl,ei,fi⟩⟩
  have lowDeg (e : ↥L) : degree blocks e.val=lam := by
    rw [projected_degree Y (shape e.val (low e.property)),←count e]
    congr 1;ext i
    constructor
    · intro h
      obtain ⟨yi,ei⟩ := mem_inter.mp h
      obtain ⟨f,t⟩ := hit i yi
      obtain ⟨il,fi⟩ := mem_inter.mp (sub f t)
      exact (noPair f e i il (mem_filter.mp fi).2 (mem_filter.mp ei).2) ▸ t
    · intro ie
      exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨e,mem_univ _,ie⟩,(mem_inter.mp (sub e ie)).2⟩
  have sides (f) (hf : f∈F) (off : f∉L) : degree blocks f≤1 := by
    rw [projected_degree Y (shape f hf)]
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨il,it⟩ := on i (mem_inter.mp hi).1
    obtain ⟨jl,jt⟩ := on j (mem_inter.mp hj).1
    exact distinct_sides bd F late (·∈L) path overlap off il jl
      (mem_filter.mp (mem_inter.mp hi).2).2 (mem_filter.mp (mem_inter.mp hj).2).2 it jt
  have touched (B) (hb : B∈blocks) : ∃e∈L,e⊆B := by
    obtain ⟨i,yi,rfl⟩ := mem_map.mp hb
    obtain ⟨e,_,el,inside⟩ := (on i yi).2
    exact ⟨e,el,(mem_powersetCard.mp inside).1⟩
  have cost : blocks.card≤L.card*lam := by
    rw [card_map]
    exact card_biUnion_le_card_mul _ T lam (fun e _=>(count e).le) |>.trans_eq (by simp)
  let R : LowRepair Q F L lam := ⟨blocks,fun B hb=>by obtain ⟨i,_,rfl⟩ := mem_map.mp hb;exact i.property,
    low,fun e he=>lowDeg ⟨e,he⟩,sides,touched,cost⟩
  refine ⟨R,map_subset_map.mpr (fun i hi=>(on i hi).1),?_⟩
  intro A many ordered
  apply map_subset_map.mpr
  intro i hi
  obtain ⟨e,ti⟩ := hit i hi
  by_contra outside
  have incl : A∩Product.star bd e.val ⊆ T e := by
    intro j hj
    obtain ⟨jl,earlier⟩ := ordered e.val e.property i (sub e ti) j hj outside
    by_contra no
    exact (precedes e i ti j (mem_inter.mpr ⟨jl,(mem_inter.mp hj).2⟩) no).not_gt earlier
  have eq := eq_of_subset_of_card_le incl ((count e).le.trans (many e.val e.property))
  exact outside (mem_inter.mp (eq ▸ ti)).1

end LowRepair
end DesignThresholds.Process
