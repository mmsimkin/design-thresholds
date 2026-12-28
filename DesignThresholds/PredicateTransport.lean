module

public import DesignThresholds.Basic

@[expose] public section

/-! Transport finite counts between decidability and finite enumeration instances. -/
namespace DesignThresholds.PartiteList.PredicateTransport
open Finset

theorem univ_filter_card {A : Type*} {p t : A→Prop} {d : DecidablePred p} {d' : DecidablePred t}
    {i i' : Fintype A} (eq : ∀ x,p x↔t x) :
    (@Finset.filter A p d (@Finset.univ A i)).card=(@Finset.filter A t d' (@Finset.univ A i')).card := by
  congr 1
  ext a
  simp only [mem_filter,mem_univ,true_and]
  exact eq a

theorem filter_card {A : Type*} {s : Finset A} {p t : A→Prop} {d : DecidablePred p} {d' : DecidablePred t}
    (eq : ∀ x,p x↔t x) : (@Finset.filter A p d s).card=(@Finset.filter A t d' s).card := by
  apply congrArg Finset.card
  ext a
  simp only [mem_filter,eq]

theorem ite_nat {p : Prop} {d d' : Decidable p} (a b : ℕ) :
    @ite ℕ p d a b=@ite ℕ p d' a b := by by_cases yes : p <;> simp [yes]

end DesignThresholds.PartiteList.PredicateTransport
