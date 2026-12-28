module

public import DesignThresholds.GabberTower
public import DesignThresholds.ExpanderPairing

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! The auxiliary directed arcs used for routing have bounded multiplicity
at each endpoint. All counts include loops and parallel indexed edges. -/
noncomputable section
namespace DesignThresholds.PartiteBox
open Finset
open scoped Classical
variable {E V : Type} [Fintype E]

theorem arc_degrees (ends : E→V×V) (k : ℕ) (v : V) :
    (univ.filter (fun a : Arc E k => (arcEnds ends a).1=v)).card=k*Tower.valency ends v ∧
    (univ.filter (fun a : Arc E k => (arcEnds ends a).2=v)).card=k*Tower.valency ends v := by
  have tally (f : E⊕E→V) : (univ.filter (fun a : Arc E k => f a.1=v)).card=
      k*((∑ e : E,if f (.inl e)=v then 1 else 0)+(∑ e : E,if f (.inr e)=v then 1 else 0)) := by
    rw [card_filter,←univ_product_univ,sum_product_right]
    change (∑ _ : Fin k,∑ a : E⊕E,if f a=v then 1 else 0)=_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Fintype.sum_sum_type]
    rfl
  have fst := tally (Sum.elim (fun e => (ends e).1) (fun e => (ends e).2))
  have snd := tally (Sum.elim (fun e => (ends e).2) (fun e => (ends e).1))
  have head (e : Arc E k) : (arcEnds ends e).1=Sum.elim (fun e => (ends e).1) (fun e => (ends e).2) e.1 := by
    rcases e with ⟨i,j⟩;cases i <;> rfl
  have tail (e : Arc E k) : (arcEnds ends e).2=Sum.elim (fun e => (ends e).2) (fun e => (ends e).1) e.1 := by
    rcases e with ⟨i,j⟩;cases i <;> rfl
  constructor
  · simpa only [head,Tower.valency,sum_add_distrib,Sum.elim_inl,Sum.elim_inr] using fst
  · simpa only [tail,Tower.valency,sum_add_distrib,Sum.elim_inl,Sum.elim_inr,add_comm] using snd

theorem fiber_sum_bound {T : Type} [Fintype T] [Fintype V] (f : T→V) (d : ℕ)
    (b : ∀ v,(univ.filter (fun t => f t=v)).card≤d) : Fintype.card T≤d*Fintype.card V := by
  have eq := sum_card_fiberwise_eq_card_filter (univ : Finset T) (univ : Finset V) f
  simpa [eq,mul_comm] using (sum_le_sum fun v (_ : v∈(univ : Finset V)) => b v)

theorem fiber_sum_type {S T : Type} [Fintype S] [Fintype T] (f : S→V) (g : T→V) (v : V) :
    (univ.filter (fun t => Sum.elim f g t=v)).card=(univ.filter (fun t => f t=v)).card+(univ.filter (fun t => g t=v)).card := by
  simp only [card_filter,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]

theorem embedding_fiber {T : Type} [Fintype T] (f : T↪V) (v : V) : (univ.filter (fun t => f t=v)).card≤1 :=
  card_le_one.mpr (fun _ h _ h' => f.injective ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm))

end DesignThresholds.PartiteBox
