module

public import DesignThresholds.ListPartitions

@[expose] public section

/-! Sum the per-face router costs on all underlying faces extending a
given partial prescription. This is the prescribed-old-label bound for
the first sparse placement. -/
noncomputable section
namespace DesignThresholds.PartiteList.Choices
open Finset
open scoped Classical
variable {F T : Type} [Fintype F] [Fintype T] {rows : T→Finset F} {X : Finset F} (G : Network rows X)

theorem atom_filter (p : F→Prop) :
    (univ.filter (fun a : Atom G => p a.1)).card=∑ f∈univ.filter p,Fintype.card (At G f) := by
  rw [card_filter,Fintype.sum_sigma,sum_filter]
  apply sum_congr rfl;intro f _
  by_cases yes : p f <;> simp [yes]

theorem site_cost (cap : ∀ f,Fintype.card (At G f)≤1171*(2*(univ.filter (fun t => f∈rows t)).card+(if f∈X then 1 else 0)))
    (d : ℕ) (size : ∀ t,(rows t).card≤d) (tested : F→Prop) (touch : T→Prop)
    (lands : ∀t,∀f∈rows t,tested f → touch t) :
    (univ.filter (fun a : Atom G => tested a.1)).card≤
      1171*(2*((univ.filter touch).card*d)+(X.filter tested).card) := by
  let faces := univ.filter tested
  have rowsum : (∑ f∈faces,(univ.filter (fun t => f∈rows t)).card)≤(univ.filter touch).card*d := by
    simp only [card_filter]
    rw [sum_comm]
    have kept (t : T) : (∑ f∈faces,if f∈rows t then 1 else 0)≤(if touch t then 1 else 0)*d := by
      rw [sum_boole]
      by_cases h : touch t
      · simp only [h,if_true,one_mul]
        exact (card_le_card (show faces.filter (·∈rows t)⊆rows t from fun _ hf => (mem_filter.mp hf).2)).trans (size t)
      · have empty : faces.filter (·∈rows t)=∅ := eq_empty_iff_forall_notMem.mpr (fun f hf =>
          h (lands t f (mem_filter.mp hf).2 (mem_filter.mp (mem_filter.mp hf).1).2))
        simp [h,empty]
    simpa only [sum_mul] using sum_le_sum (fun t (_ : t∈univ) => kept t)
  have actuals : (∑ f∈faces,if f∈X then 1 else 0)=(X.filter tested).card := by
    have ss : faces.filter (·∈X)=X.filter tested := by ext f;simp [faces,and_comm]
    rw [sum_boole,ss]
    rfl
  rw [atom_filter]
  apply (sum_le_sum (fun f (_ : f∈faces) => cap f)).trans
  rw [←mul_sum,sum_add_distrib,←mul_sum,actuals]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ rowsum) _)

theorem incident_pieces (near : ∀ a : Atom G,(univ.filter (fun j => a∈members G j)).card≤120)
    (P : Atom G→Prop) :
    (univ.filter (fun j => ∃a∈members G j,P a)).card≤(univ.filter P).card*120 := by
  have sub : (univ.filter (fun j => ∃a∈members G j,P a))⊆
      (univ.filter P).biUnion (fun a => univ.filter (fun j => a∈members G j)) := by
    intro j h;obtain ⟨a,ha,hit⟩ := (mem_filter.mp h).2
    exact mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,hit⟩,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ (fun a _ => near a))

end DesignThresholds.PartiteList.Choices
