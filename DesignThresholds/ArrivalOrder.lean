module

public import DesignThresholds.Process
public import DesignThresholds.BulkProduct
public import Mathlib.Data.Fintype.Sort
public import Mathlib.Order.Prod.Lex.Basic

@[expose] public section

/-! Generate an exact uniform order of physical blocks by sorting independent
categorical arrival bands, using an independent uniform ordering within ties.
The rank comparisons are determined by the two marks and priorities involved. -/
noncomputable section
namespace DesignThresholds.Process.Arrival
open Finset Bulk.Product
open scoped Classical
variable {E Ω : Type} [Fintype E] [Fintype Ω] {N : ℕ}

def key (v : Fin N→ℕ) (i : Fin N) : Lex (ℕ × Fin N) := toLex (v i,i)
def keys (v : Fin N→ℕ) := univ.image (key v)
theorem key_inj (v : Fin N→ℕ) : Function.Injective (key v) :=
  fun _ _ eq => congrArg (fun p => (ofLex p).2) eq
theorem key_size (v : Fin N→ℕ) : (keys v).card=N := by
  rw [keys,card_image_of_injective _ (key_inj v),card_univ,Fintype.card_fin]
def labelled (v : Fin N→ℕ) : Fin N ≃ ↥(keys v) :=
  Equiv.ofBijective (fun i => ⟨key v i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩) ⟨
    fun _ _ eq => key_inj v (congrArg Subtype.val eq),fun a=>by
      obtain ⟨i,_,eq⟩ := mem_image.mp a.property
      exact ⟨i,Subtype.ext eq⟩⟩
def sorter (v : Fin N→ℕ) : Equiv.Perm (Fin N) :=
  (labelled v).trans ((keys v).orderIsoOfFin (key_size v)).symm.toEquiv

private theorem sorter_lt (v : Fin N→ℕ) (i j : Fin N) :
    sorter v i<sorter v j ↔ v i<v j ∨ v i=v j ∧ i<j := by
  exact ((keys v).orderIsoOfFin (key_size v)).symm.lt_iff_lt.trans Prod.Lex.toLex_lt_toLex

def order (priority : E ≃ Fin N) (band : Ω→ℕ) (x : E→Ω) : E ≃ Fin N :=
  priority.trans (sorter (fun i => band (x (priority.symm i))))

omit [Fintype E] [Fintype Ω] in
theorem order_lt (priority : E ≃ Fin N) (band : Ω→ℕ) (x : E→Ω) (i j : E) :
    order priority band x i<order priority band x j ↔
      band (x i)<band (x j) ∨ band (x i)=band (x j) ∧ priority i<priority j := by
  simpa only [order,Equiv.trans_apply,Equiv.symm_apply_apply] using
    sorter_lt (fun k => band (x (priority.symm k))) (priority i) (priority j)

/-- Before dividing by the number of priorities, the expected payoff of the
induced order equals the sum of its values over all orders. This applies to any
event on prefixes, including the hitting-time event. -/
theorem uniform_order [DecidableEq E] (w : Ω→ℝ) (total : ∑ o,w o=1) (band : Ω→ℕ) (pay : (E ≃ Fin N)→ℝ) :
    (∑ π : E ≃ Fin N,∑ x : E→Ω,(∏i,w (x i))*pay (order π band x))=∑ π,pay π := by
  let v (y : Fin N→Ω) := sorter (fun i => band (y i))
  have reindex (π : E ≃ Fin N) :
      (∑ x : E→Ω,(∏i,w (x i))*pay (order π band x))=
        ∑ y : Fin N→Ω,(∏i,w (y i))*pay (π.trans (v y)) := by
    apply Fintype.sum_equiv (π.arrowCongr (Equiv.refl Ω))
    intro x
    have prod := π.symm.prod_comp (fun i => w (x i))
    change (∏i,w (x i))*pay _=(∏i,w (x (π.symm i)))*pay _
    rw [prod]
    rfl
  simp_rw [reindex]
  rw [sum_comm]
  have inner (y : Fin N→Ω) : (∑ π : E ≃ Fin N,pay (π.trans (v y)))=∑ π,pay π := by
    apply Fintype.sum_equiv ((Equiv.refl E).equivCongr (v y))
    intro π
    apply congrArg pay
    ext i
    rfl
  simp_rw [←mul_sum,inner]
  rw [←sum_mul,←Fintype.prod_sum]
  simp [total]

/-- A success bound for each fixed priority yields the identical bound for the
original fraction of physical orders. -/
theorem fraction_of_bands {V : Type} [DecidableEq V] (Q F : Finset (Finset V)) (lam : ℕ)
    (w : Ω→ℝ) (nonneg : ∀o,0≤w o) (total : ∑o,w o=1) (band : Ω→ℕ) (δ : ℝ)
    (bound : ∀ π : ↥Q ≃ Fin Q.card,
      1-δ≤prob (⟨fun _ o => w o,fun _ => nonneg,fun _ => total⟩ : Law (fun _ : ↥Q => Ω))
        (fun x => Good Q F lam (order π band x))) :
    1-δ≤fraction Q F lam := by
  let pay (π : ↥Q ≃ Fin Q.card) : ℝ := if Good Q F lam π then 1 else 0
  let ords := (univ : Finset (↥Q ≃ Fin Q.card))
  have eq := uniform_order w total band pay
  have cost (π : ↥Q ≃ Fin Q.card) : 1-δ≤∑ x : ↥Q→Ω,(∏i,w (x i))*pay (order π band x) := by
    apply (bound π).trans_eq
    unfold prob
    apply sum_congr rfl
    intro x _
    by_cases yes : Good Q F lam (order π band x) <;> simp [pay,yes]
  have estimate := sum_le_sum (s:=ords) (fun π _ => cost π)
  change _≤∑ π : ↥Q ≃ Fin Q.card,_ at estimate
  have counted := estimate.trans_eq eq
  rw [sum_const,nsmul_eq_mul] at counted
  have hits : (∑ π,pay π)=((ords.filter (Good Q F lam)).card:ℝ) := by
    simp only [pay,sum_boole,ords]
  have someOrder : Nonempty (↥Q ≃ Fin Q.card) := ⟨Fintype.equivFinOfCardEq (Fintype.card_coe Q)⟩
  have pos : (0:ℝ)<ords.card := Nat.cast_pos.mpr (card_pos.mpr (someOrder.elim (fun a=>⟨a,mem_univ _⟩)))
  unfold fraction
  apply (le_div_iff₀ pos).mpr
  rw [mul_comm,←hits]
  exact counted

end DesignThresholds.Process.Arrival
