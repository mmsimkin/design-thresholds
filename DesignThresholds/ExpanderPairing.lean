module

public import DesignThresholds.CutVariation
public import DesignThresholds.TerminalPairing

@[expose] public section

/-! The expansion step in Appendix A's linear-cost pairing construction.
There are k separate arcs in each direction for every indexed graph edge. -/
noncomputable section
namespace DesignThresholds.PartiteBox
open Finset
open scoped Classical
variable {V E S T : Type*} [Fintype V] [Fintype E] [Fintype S] [Fintype T]

abbrev Arc (E : Type*) (k : ℕ) := (E⊕E)×Fin k

def arcEnds (ends : E→V×V) {k : ℕ} (a : Arc E k) : V×V :=
  Sum.elim ends (fun e => (ends e).swap) a.1

omit [Fintype V] in
private theorem outgoing_card (ends : E→V×V) (k : ℕ) (W : Finset V) :
    (univ.filter (fun a : Arc E k => (arcEnds ends a).1∈W ∧ (arcEnds ends a).2∉W)).card=(cut ends W).card*k := by
  let fwd := univ.filter (fun e => (ends e).1∈W ∧ (ends e).2∉W)
  let rev := univ.filter (fun e => (ends e).1∉W ∧ (ends e).2∈W)
  have all : cut ends W=fwd∪rev := by ext e;rw [cut,mem_filter]; simp [cross,fwd,rev]
  have disj : Disjoint fwd rev := disjoint_left.mpr (fun _ h k => (mem_filter.mp k).2.1 (mem_filter.mp h).2.1)
  have same : univ.filter (fun a : Arc E k => (arcEnds ends a).1∈W ∧ (arcEnds ends a).2∉W)=
      (fwd.disjSum rev)×ˢ(univ : Finset (Fin k)) := by
    ext ⟨i,j⟩; rw [mem_filter]; cases i <;> simp [arcEnds,fwd,rev,and_comm]
  rw [same,card_product,card_univ,Fintype.card_fin,card_disjSum,all,card_union_of_disjoint disj]

/-- Arbitrary equally numerous choices of signed terminals can be paired
using only pairs at a common vertex and the fixed pairs along unused arcs.
The choices of pairs may depend on the remaining terminals. -/
theorem expander_pairing (ends : E→V×V) {a : ℝ}
    (expands : ∀ W : Finset V,2*W.card≤Fintype.card V → a*W.card≤((cut ends W).card:ℝ))
    (k : ℕ) (copies : 1≤k*a) (src : S↪V) (snk : T↪V) (total : Fintype.card S=Fintype.card T) :
    ∃ pairs : (S⊕Arc E k)≃(T⊕Arc E k), ∀ i,
      Sum.elim src (fun e => (arcEnds ends e).2) i=Sum.elim snk (fun e => (arcEnds ends e).1) (pairs i) ∨
        ∃ e : Arc E k,i=Sum.inr e ∧ pairs i=Sum.inr e := by
  apply pair_terminals src snk _ _ total
  intro W
  rw [outgoing_card]
  let X := univ\W
  have number : X.card+W.card=Fintype.card V := by simpa [X] using card_sdiff_add_card_eq_card (subset_univ W)
  have enough (C : Finset V) (small : 2*C.card≤Fintype.card V) : C.card≤(cut ends C).card*k := by
    have a₁ := mul_le_mul_of_nonneg_right copies (Nat.cast_nonneg C.card (α:=ℝ))
    have a₂ := mul_le_mul_of_nonneg_left (expands C small) (Nat.cast_nonneg k (α:=ℝ))
    exact_mod_cast (by linarith only [a₁,a₂] : (C.card:ℝ)≤((cut ends C).card:ℝ)*k)
  have same : cut ends X=cut ends W := by ext e; rw [cut, cut, mem_filter, mem_filter]; simp only [mem_univ,true_and,cross,X,mem_sdiff,not_not];tauto
  by_cases small : 2*W.card≤Fintype.card V
  · have inj : (univ.filter (fun i => src i∈W)).card≤W.card :=
      card_le_card_of_injOn src (fun _ hi => (mem_filter.mp hi).2) src.injective.injOn
    exact inj.trans ((enough W small).trans (Nat.le_add_left ..))
  · have cap := enough X (by omega)
    rw [same] at cap
    have inj : (univ.filter (fun i => snk i∉W)).card≤X.card :=
      card_le_card_of_injOn snk (fun _ hi => mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩) snk.injective.injOn
    have split := card_filter_add_card_filter_not (s:=(univ : Finset T)) (fun i => snk i∈W)
    have srcSize := card_le_card (filter_subset (fun i => src i∈W) univ)
    rw [card_univ,total] at srcSize
    rw [card_univ] at split
    omega

end DesignThresholds.PartiteBox
