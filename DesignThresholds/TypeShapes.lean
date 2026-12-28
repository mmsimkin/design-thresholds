module

public import DesignThresholds.BoxCorrection
public import DesignThresholds.CapacityUnits
public import DesignThresholds.ColumnLoads

@[expose] public section

/-! The fixed box list for a single face type. The same indexed copies serve
all bounded targets with the required vanishing projections. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset PartiteBox Matrix
open scoped Classical
variable {A V E : Type} [Fintype A] [Fintype V] [Fintype E]

structure Stock (A V : Type) where
  Tag : Type
  [finite : Fintype Tag]
  shape : Tag→Box A V

attribute [instance] Stock.finite

def Stock.load (L : Stock A V) (w : A→V) :=
  ∑ S : Finset A,(univ.filter (fun t => (L.shape t).vertex S=w)).card

def repairWidth (r B : ℕ) := (2^r*(4^r*B+1))*17^r+12

def spill (r B : ℕ) := 2^r*(4^r*B+1)+2^r*(14^r*repairWidth r B)

def stockOf (C : (A→V)→ℕ) (alt : UnitIndex C→A→V) (ends : E→V×V) (earlier : Finset (Finset A))
    (N : ℕ) : Stock A V where
  Tag := UnitIndex C ⊕ (Tensor.Column V E earlier × Fin N)
  shape := Sum.elim (fun t => peakBox t.1 (alt t)) (fun c => columnBox ends c.1.val)

theorem stock_admissible (C : (A→V)→ℕ) (alt : UnitIndex C→A→V) (ends : E→V×V) (earlier : Finset (Finset A))
    (prior : Tensor.Admissible earlier univ) (N : ℕ) (t : (stockOf C alt ends earlier N).Tag) :
    Tensor.Admissible earlier ((stockOf C alt ends earlier N).shape t).delta := by
  cases t with
  | inl t => exact prior
  | inr c => exact c.1.property

theorem stock_load (C : (A→V)→ℕ) (alt : UnitIndex C→A→V) (ends : E→V×V) (earlier : Finset (Finset A))
    (deg : ∀ v,Tower.valency ends v≤13) (B : ℕ)
    (cap : ∀ S : Finset A,S.Nonempty → ∀ w,Peaks.load univ (fun t : UnitIndex C => t.1) alt S w≤4^Fintype.card A*B+1)
    (w : A→V) : (stockOf C alt ends earlier (repairWidth (Fintype.card A) B)).load w≤C w+spill (Fintype.card A) B := by
  let N := repairWidth (Fintype.card A) B
  let peak (S : Finset A) := Peaks.load univ (fun t : UnitIndex C => t.1) alt S w
  let boxes (S : Finset A) := (univ.filter (fun c : Tensor.Column V E earlier => (columnBox ends c.val).vertex S=w)).card*N
  have split : (stockOf C alt ends earlier N).load w=(∑ S,peak S)+(∑ S,boxes S) := by
    unfold Stock.load
    rw [←sum_add_distrib]
    apply sum_congr rfl;intro S _
    rw [card_filter]
    change (∑ t : UnitIndex C⊕(Tensor.Column V E earlier × Fin N),if ((stockOf C alt ends earlier N).shape t).vertex S=w then 1 else 0)=_
    rw [Fintype.sum_sum_type]
    congr 1
    · exact (card_filter ..).symm
    · change (∑ c : Tensor.Column V E earlier × Fin N,if (columnBox ends c.1.val).vertex S=w then 1 else 0)=_
      rw [←univ_product_univ,sum_product]
      dsimp [boxes]
      rw [card_filter,sum_mul]
      apply sum_congr rfl; intro c _
      by_cases hit : (columnBox ends c.val).vertex S=w <;> simp [hit]
  have base : peak ∅=C w := by
    have empty (u v : A→V) : Peaks.corner ∅ u v=u := by funext i;simp [Peaks.corner]
    simp only [peak,Peaks.load,card_filter,Fintype.sum_sigma]
    rw [sum_eq_single w]
    · simp [empty]
    · intro u _ ne; simp [empty,ne]
    · simp
  have caps : ∑ S,peak S≤C w+2^Fintype.card A*(4^Fintype.card A*B+1) := by
    rw [←sum_erase_add (s:=(univ : Finset (Finset A))) peak (mem_univ ∅),base,add_comm]
    apply Nat.add_le_add_left
    apply (sum_le_sum (fun S h => cap S (nonempty_iff_ne_empty.mpr (mem_erase.mp h).1) w)).trans
    rw [sum_const,nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ ((univ.erase (∅ : Finset A)).card_le_univ.trans_eq Fintype.card_finset)
  have caps' : ∑ S,boxes S≤2^Fintype.card A*(14^Fintype.card A*N) := by
    apply (sum_le_sum (fun S (_ : S∈univ) => Nat.mul_le_mul_right N (corner_axes ends earlier S w deg))).trans_eq
    simp
  rw [split]
  simpa only [spill,add_assoc,N] using Nat.add_le_add caps caps'

end DesignThresholds.PartiteList
