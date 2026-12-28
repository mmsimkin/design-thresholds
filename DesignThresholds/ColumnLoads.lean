module

public import DesignThresholds.SignedCorners

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! A bounded-degree graph gives boundedly many graph-box corners through
each cell. The estimate counts all indexed directions and repeated corners,
including those on loops or singleton factors. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset PartiteBox
open scoped Classical
variable {A V E : Type*} [Fintype A] [Fintype V] [Fintype E]

def cornerValue (ends : E→V×V) (negative : Bool) : E⊕V→V
  | .inl e => if negative then (ends e).1 else (ends e).2
  | .inr u => u

theorem corner_axis (ends : E→V×V) (negative : Bool) (v : V) {D : ℕ} (deg : Tower.valency ends v≤D) :
    (univ.filter (fun a => cornerValue ends negative a=v)).card≤D+1 := by
  simp only [card_filter,Fintype.sum_sum_type]
  have positive (e : E) : (if cornerValue ends negative (.inl e)=v then 1 else 0)≤
      ((if (ends e).1=v then 1 else 0)+(if (ends e).2=v then 1 else 0)) := by
    cases negative <;> simp [cornerValue]
  have cnt : (∑ j : V,if cornerValue ends negative (.inr j)=v then 1 else 0)=1 := by simp [cornerValue]
  exact Nat.add_le_add ((sum_le_sum (fun e _ => positive e)).trans deg) cnt.le

theorem corner_axes (ends : E→V×V) (earlier : Finset (Finset A)) (S : Finset A) (w : A→V)
    {D : ℕ} (deg : ∀ v,Tower.valency ends v≤D) :
    (univ.filter (fun c : Tensor.Column V E earlier => (columnBox ends c).vertex S=w)).card≤
      (D+1)^Fintype.card A := by
  let choices (i : A) := univ.filter (fun a => cornerValue ends (decide (i∈S)) a=w i)
  have proper (i : A) (c : A→E⊕V) : (columnBox ends c).vertex S i=cornerValue ends (decide (i∈S)) (c i) := by
    cases h : c i <;> by_cases hi : i∈S <;> simp [Box.vertex,Peaks.corner,columnBox,cornerValue,h,hi]
  have bound := card_le_card_of_injOn (fun c : Tensor.Column V E earlier => c.val)
    (t:=Fintype.piFinset choices) (s:=univ.filter (fun c : Tensor.Column V E earlier => (columnBox ends c).vertex S=w))
    (fun c hc => Fintype.mem_piFinset.mpr (fun i => mem_filter.mpr ⟨mem_univ _,
      (proper i c).symm.trans (congrFun (mem_filter.mp hc).2 i)⟩)) Subtype.val_injective.injOn
  apply bound.trans
  rw [Fintype.card_piFinset]
  simpa using (prod_le_prod' (s:=(univ : Finset A)) (f:=fun i => (choices i).card) (g:=fun _ => D+1) (fun i _ => corner_axis ends _ _ (deg (w i))))

end DesignThresholds.PartiteList
