module

public import DesignThresholds.LowStars
public import DesignThresholds.PivotSample

@[expose] public section

/-! Exact finite factorial-moment inputs in the critical window. -/
noncomputable section
namespace DesignThresholds.Process
open Finset Bernoulli
open scoped Classical
variable {E I : Type*} [DecidableEq E] [DecidableEq I]

/-- Two disjoint coordinate sets and arbitrary local tests factor in the
actual finite Bernoulli law. -/
theorem binary_local_law {Q A B : Finset E} (ha : A⊆Q) (hb : B⊆Q) (dis : Disjoint A B)
    (p : ℝ) (a b : Finset E→Prop) :
    prob Q p (fun H=>a (H∩A) ∧ b (H∩B)) = prob A p a * prob B p b := by
  have same (H : Finset E) : (a (H∩A) ∧ b (H∩B)) ↔ a ((H∩(A∪B))∩A) ∧ b ((H∩(A∪B))∩B) := by
    simp [inter_assoc]
  rw [prob_congr p (fun H _=>same H),prob_inter Q (A∪B) (union_subset ha hb) p
    (fun H=>a (H∩A) ∧ b (H∩B)),←expect_indicator,expect_union _ _ dis]
  calc _ = expect A p (fun H=> (if a H then (1:ℝ) else 0)*prob B p b) := by
         apply Bernoulli.expect_congr;intro H hH
         rw [←expect_indicator B p b,←expect_const_mul]
         apply Bernoulli.expect_congr;intro J hJ
         have ja := disjoint_iff_inter_eq_empty.mp (dis.symm.mono_left hJ)
         have hb' := disjoint_iff_inter_eq_empty.mp (dis.mono_left hH)
         simp only [union_inter_distrib_right,inter_eq_left.mpr hH,inter_eq_left.mpr hJ,ja,hb',union_empty,empty_union]
         by_cases l : a H <;> by_cases r : b J <;> simp [l,r]
       _ = _ := by rw [expect_mul_const,expect_indicator]

theorem disjoint_local_law (Q : Finset E) (G : Finset I) (A : I→Finset E)
    (inside : ∀i∈G,A i⊆Q) (dis : (G:Set I).PairwiseDisjoint A)
    (p : ℝ) (test : I→Finset E→Prop) :
    prob Q p (fun H=>∀i∈G,test i (H∩A i)) = ∏i∈G,prob (A i) p (test i) := by
  induction G using Finset.induction_on with
  | empty => simp [prob_true]
  | @insert i G hi ih =>
    let T := G.biUnion A
    have tg : ∀j∈G,A j⊆T := fun j hj=>subset_biUnion_of_mem A hj
    have dt : Disjoint (A i) T := by
      refine disjoint_left.mpr fun e he et=>?_
      obtain ⟨j,hj,ej⟩ := mem_biUnion.mp et
      exact disjoint_left.mp (dis (mem_insert_self ..) (mem_insert_of_mem hj)
        (fun x=>hi (x ▸ hj))) he ej
    have eq (H : Finset E) : (∀j∈insert i G,test j (H∩A j)) ↔
        test i (H∩A i) ∧ ∀j∈G,test j ((H∩T)∩A j) := by
      simp only [forall_mem_insert,inter_assoc]
      exact and_congr_right fun _=>forall₂_congr fun j hj=>by rw [inter_eq_right.mpr (tg j hj)]
    rw [prob_congr p (fun H _=>eq H),prod_insert hi]
    rw [binary_local_law (inside i (mem_insert_self ..))
      (biUnion_subset.mpr fun j hj=>inside j (mem_insert_of_mem hj)) dt p (test i)
      (fun H=>∀j∈G,test j (H∩A j))]
    have reduced := ih (fun j hj=>inside j (mem_insert_of_mem hj)) (fun j hj k hk=>dis (mem_insert_of_mem hj) (mem_insert_of_mem hk))
    conv_rhs => rw [←reduced]
    congr 1
    rw [←prob_inter Q T (biUnion_subset.mpr fun j hj=>inside j (mem_insert_of_mem hj)) p (fun H=>∀j∈G,test j (H∩A j))]
    apply prob_congr;intro H _
    exact forall₂_congr fun j hj=>by rw [inter_assoc,inter_eq_right.mpr (tg j hj)]

/-- Binomial probability of fewer than l hits among m distinct blocks. -/
def binomialSmall (m l : ℕ) (p : ℝ) := ∑j∈range l,(m.choose j:ℝ)*p^j*(1-p)^(m-j)

theorem underfull_exact (A : Finset E) (p : ℝ) (l : ℕ) :
    prob A p (fun H=>H.card<l) = binomialSmall A.card l p := by
  have eq : @Finset.filter _ (fun H : Finset E=>H.card<l) (fun _=>Classical.propDecidable _) A.powerset = (range l).biUnion (fun j=>A.powersetCard j) := by
    ext H;simp [mem_powersetCard,and_comm]
  have dis : (range l:Set ℕ).PairwiseDisjoint (fun j=>A.powersetCard j) := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun H hi hj=>ne ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)
  unfold prob binomialSmall
  rw [eq,sum_biUnion dis]
  apply sum_congr rfl;intro j _
  have each (H) (hh : H∈A.powersetCard j) : weight A H p = p^j*(1-p)^(A.card-j) := by
    obtain ⟨sub,card⟩ := mem_powersetCard.mp hh
    rw [weight,card_sdiff_of_subset sub,card]
  simp [sum_congr rfl each,mul_assoc]

end DesignThresholds.Process
