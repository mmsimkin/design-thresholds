module

public import DesignThresholds.CornerCounts

@[expose] public section

/-! Common extensions of finite lists of boxes. A single tuple is assigned to
all corners of a box. Fiber counting and averaging keep every prescribed
mixed face bounded, uniformly in the number of labels. -/
noncomputable section
namespace DesignThresholds.PartiteBox.Peaks
open Finset
open scoped Classical
variable {A F V K P J : Type*} [Fintype A] [Fintype F] [Fintype V] [Fintype P] [Fintype J]
local notation "m" => Fintype.card V

def restrictions (copies : Finset K) (row : K→P→A→V) (S : Finset A) (u : A→V) :=
  (copies×ˢ(univ : Finset P)).filter (fun t => agrees S (row t.1 t.2) u)

def mixedLoad (copies : Finset K) (row : K→P→A→V) (exts : K→F→V)
    (S : Finset A) (T : Finset F) (u : A→V) (v : F→V) :=
  ((restrictions copies row S u).filter (fun t => agrees T (exts t.1) v)).card

omit [Fintype F] [Fintype V] in
private theorem agree_symm (S : Finset F) (v w : F→V) : agrees S v w ↔ agrees S w v :=
  ⟨fun h i hi => (h i hi).symm,fun h i hi => (h i hi).symm⟩

private theorem eqAt {I U : Type*} (S : Finset I) (x y z : I→U) (h : agrees S y z) :
    agrees S x z ↔ agrees S x y :=
  ⟨fun f i hi => (f i hi).trans (h i hi).symm,fun f i hi => (f i hi).trans (h i hi)⟩

omit [Fintype A] in
theorem mixed_sum (copies : Finset K) (row : K→P→A→V) (exts : K→F→V)
    (S : Finset A) (T : Finset F) (u : A→V) :
    ∑ v : F→V,mixedLoad copies row exts S T u v=(restrictions copies row S u).card*m^(Fintype.card F-T.card) := by
  simp only [mixedLoad,card_filter]
  rw [sum_comm]
  have count (w : F→V) : (∑ v : F→V,if agrees T w v then 1 else 0)=m^(Fintype.card F-T.card) := by
    simpa only [card_filter,agree_symm T w] using fiber_size T w
  simp [count]

omit [Fintype A] in
theorem extend_one [Nonempty V] (copies : Finset K) (row : K→P→A→V) (exts : K→F→V)
    (left : J→Finset A) (right : J→Finset F) (newRow : P→A→V) (B : ℕ)
    (budget : ∀ j u,(restrictions copies row (left j) u).card≤B*m^(right j).card) :
    ∃ v : F→V,∀ j p,mixedLoad copies row exts (left j) (right j) (newRow p) v≤Fintype.card J*Fintype.card P*B := by
  let cost (v : F→V) := ∑ j,∑ p,mixedLoad copies row exts (left j) (right j) (newRow p) v
  have estimate (j : J) (p : P) : ∑ v,mixedLoad copies row exts (left j) (right j) (newRow p) v≤
      B*Fintype.card (F→V) := by
    rw [mixed_sum,Fintype.card_fun]
    apply (Nat.mul_le_mul_right _ (budget j (newRow p))).trans_eq
    rw [mul_assoc,←pow_add,Nat.add_sub_of_le (right j).card_le_univ]
  have sum : ∑ v,cost v≤∑ _v : F→V,Fintype.card J*Fintype.card P*B := by
    unfold cost
    rw [sum_comm]
    calc
      _ ≤ ∑ _j : J,∑ _p : P,B*Fintype.card (F→V) := by
        apply sum_le_sum;intro j _
        rw [sum_comm];exact sum_le_sum (fun p _ => estimate j p)
      _ = _ := by simp;ring
  obtain ⟨v,_,good⟩ := exists_le_of_sum_le univ_nonempty sum
  exact ⟨v,fun j p => (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ p)).trans
    ((single_le_sum (f:=fun j => ∑ p,mixedLoad copies row exts (left j) (right j) (newRow p) v)
      (fun _ _ => Nat.zero_le _) (mem_univ j)).trans good)⟩

omit [Fintype A] in
/-- All copies are extended together. The bound counts repeated corners
within a copy, and each copy uses one common tuple in the new parts. -/
theorem spread [Nonempty V] (copies : Finset K) (row : K→P→A→V)
    (left : J→Finset A) (right : J→Finset F) (B : ℕ)
    (budget : ∀ j u,(restrictions copies row (left j) u).card≤B*m^(right j).card) :
    ∃ exts : K→F→V,∀ j u v,mixedLoad copies row exts (left j) (right j) u v≤
      Fintype.card J*Fintype.card P*B+Fintype.card P := by
  induction copies using Finset.induction_on with
  | empty => exact ⟨fun _ _ => Classical.choice inferInstance,by simp [mixedLoad,restrictions]⟩
  | @insert t C fresh ih =>
    have small (j : J) (u : A→V) : (restrictions C row (left j) u).card≤B*m^(right j).card := by
      apply (card_le_card (filter_subset_filter _ (product_subset_product (subset_insert t C) Subset.rfl))).trans (budget j u)
    obtain ⟨exts,cap⟩ := ih small
    obtain ⟨a,low⟩ := extend_one C row exts left right (row t) B small
    let next := Function.update exts t a
    have keep (k : K) (hk : k∈C) : next k=exts k := Function.update_of_ne (show k≠t from fun eq => fresh (eq ▸ hk)) ..
    refine ⟨next,?_⟩
    intro j u v
    let test (k : K) (p : P) := agrees (left j) (row k p) u ∧ agrees (right j) (next k) v
    let old := mixedLoad C row exts (left j) (right j) u v
    let added := (univ.filter (test t)).card
    have split : mixedLoad (insert t C) row next (left j) (right j) u v=added+old := by
      have calcLoad (L : Finset K) (f : K→F→V) :
          mixedLoad L row f (left j) (right j) u v=∑ k∈L,∑ p : P,
              if agrees (left j) (row k p) u ∧ agrees (right j) (f k) v then 1 else 0 := by
        simp only [mixedLoad,restrictions,filter_filter,card_filter,sum_product]
      rw [calcLoad,sum_insert fresh]
      unfold added old
      rw [calcLoad,card_filter]
      congr 1
      apply sum_congr rfl
      intro k hk
      rw [keep k hk]
    rw [split]
    by_cases possible : ∃ p,test t p
    · obtain ⟨p,hleft,hright⟩ := possible
      have same : old=mixedLoad C row exts (left j) (right j) (row t p) a := by
        dsimp only [test,next] at hright
        rw [Function.update_self] at hright
        dsimp [old,mixedLoad,restrictions]
        congr 1
        ext k
        simp [eqAt _ _ _ _ hleft,eqAt _ _ _ _ hright]
      exact (Nat.add_le_add (univ.filter (test t)).card_le_univ ((same.le).trans (low j p))).trans_eq (Nat.add_comm ..)
    · have empty : univ.filter (test t)=∅ := by
        ext p;simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false];exact fun h => possible ⟨p,h⟩
      simpa [added,empty,old] using cap j u v

end DesignThresholds.PartiteBox.Peaks
