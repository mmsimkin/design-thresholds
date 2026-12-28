module

public import DesignThresholds.HistoryDisintegration
public import DesignThresholds.BandRates
public import DesignThresholds.PivotSample

@[expose] public section

/-! Transfer the dependent theorem to the actual auxiliary bits off the low
stars. Every block in the revealed domain may be included as a dummy at this
step, since the repair assigns zero residual demand to each low face. -/
noncomputable section
namespace DesignThresholds.Process.Arrival
open Finset Bulk.Product
open scoped Classical
variable {V : Type} [DecidableEq V] {Q : Finset (Finset V)}

private theorem auxiliary_off (P : Rates) (Q F H C : Finset (Finset V)) (m : Finset V→ℕ) :
    Bernoulli.prob (Q\H) P.aux (fun A=>¬Robust.Decomposes F ∅ m ((C∪A)∪H))≤
      Bernoulli.prob Q P.aux (fun A=>¬Robust.Decomposes F ∅ m (C∪A)) := by
  rw [←Bernoulli.prob_inter Q (Q\H) sdiff_subset P.aux]
  apply Bernoulli.prob_mono_event P.aux_nn P.aux_le
  intro A aq bad solved
  obtain ⟨Y,allowed,deg⟩ := solved
  apply bad;refine ⟨Y,?_,deg⟩
  simp only [sdiff_empty] at allowed ⊢
  intro e he
  rcases mem_union.mp (allowed he) with old|extra
  · exact mem_union_left _ (mem_union_left _ old)
  by_cases seen : e∈H
  · exact mem_union_right _ seen
  exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨extra,mem_sdiff.mpr ⟨aq extra,seen⟩⟩))

theorem paid_history (P : Rates) (H F : Finset (Finset V)) (y : Q→Mark)
    (ok : Finset (Finset V)→Prop) (m : Finset V→ℕ) (δ : ℝ)
    (charge : Dependent.failure (fun C=>Bernoulli.weight (Q\H) C P.core) ((Q\H).powerset.filter ok) id Q F ∅ m P.aux ≤
      Dependent.mass (fun C=>Bernoulli.weight (Q\H) C P.core) ((Q\H).powerset.filter ok)*δ) :
    let D := Q\H
    let core := fun x : Q→Mark=>flags D x Prod.fst
    let aux := fun x : Q→Mark=>flags D x (fun z=>z.2.1)
    prob (P.law Q) (fun x=>pinned H y x ∧ ok (core x) ∧ ¬Robust.Decomposes F ∅ m ((core x∪aux x)∪H)) ≤
      prob (P.law Q) (fun x=>pinned H y x ∧ ok (core x))*δ := by
  intro D core aux
  let w (C : Finset (Finset V)) := Bernoulli.weight D C P.core
  let prefixMass := ∏ i∈observed Q H,P.weight (y i)
  have prefix_nn : 0≤prefixMass := prod_nonneg (fun i _=>P.nonneg (y i))
  let bad (C A : Finset (Finset V)) := ¬Robust.Decomposes F ∅ m ((C∪A)∪H)
  have badLaw := history_law H y (fun C A=>ok C ∧ bad C A) P.core_nn P.core_le P.aux_nn P.aux_le P.room P.bands P.late_le
  have okLaw := history_law H y (fun C _=>ok C) P.core_nn P.core_le P.aux_nn P.aux_le P.room P.bands P.late_le
  have den : Bernoulli.expect D P.core (fun C=>Bernoulli.prob D P.aux (fun _=>ok C))=
      Dependent.mass w (D.powerset.filter ok) := by
    unfold Bernoulli.expect Dependent.mass;rw [sum_filter]
    apply sum_congr rfl;intro C _
    by_cases yes : ok C
    · simp [yes,Bernoulli.prob_true,w]
    · simp [yes,Bernoulli.prob,w]
  have num : Bernoulli.expect D P.core (fun C=>Bernoulli.prob D P.aux (fun A=>ok C ∧ bad C A)) ≤
      Dependent.failure w (D.powerset.filter ok) id Q F ∅ m P.aux := by
    unfold Bernoulli.expect Dependent.failure;rw [sum_filter]
    apply sum_le_sum;intro C _
    by_cases yes : ok C
    · simp only [yes,true_and,if_true,id_eq]
      exact mul_le_mul_of_nonneg_left (auxiliary_off P Q F H C m) (Bernoulli.weight_nonneg P.core_nn P.core_le)
    · simp [yes,Bernoulli.prob]
  apply badLaw.le.trans
  apply le_trans (mul_le_mul_of_nonneg_left (num.trans charge) prefix_nn)
  rw [←mul_assoc]
  apply le_of_eq
  exact congrArg (·*δ) ((congrArg (prefixMass*·) den).symm.trans okLaw.symm)

end DesignThresholds.Process.Arrival
