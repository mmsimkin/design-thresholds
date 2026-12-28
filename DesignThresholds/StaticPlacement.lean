module

public import DesignThresholds.PlacementBounds
public import DesignThresholds.Basic

@[expose] public section

/-! Repeated sparse placements with prescribed roots. A charged site costs
at most its width. An uncharged site can increase a test only while its
previous load is below half the test budget. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset
open scoped Classical
variable {S V : Type*} [DecidableEq V]
local notation "Face" => Finset V

theorem sparse_placements (sites : Finset S) (width : ℕ) (tests : Set Face) (cap : Face→ℝ)
    (charge : S→Face→Prop) (ok : S→Finset Face→Prop) (valid : Face→Prop)
    (sources : ∀ C∈tests,(((sites.filter (fun s => charge s C)).card:ℝ)+1)*width≤cap C/2)
    (place : ∀ s∈sites,∀ W : Finset Face,(∀ e∈W,valid e) → (∀ C∈tests,(degree W C:ℝ)≤cap C) →
      ∃ J,ok s J ∧ (∀ e∈J,valid e) ∧ J.card≤width ∧ Disjoint J W ∧
        ∀ e∈J,∀ C∈tests,C⊆e → ¬charge s C → (degree W C:ℝ)<cap C/2) :
    ∃ J : S→Finset Face,(∀ s∈sites,ok s (J s)) ∧
      (sites : Set S).PairwiseDisjoint J ∧ (∀ e∈sites.biUnion J,valid e) ∧
      ∀ C∈tests,(degree (sites.biUnion J) C:ℝ)≤cap C := by
  let slack (D : Finset S) (C : Face) := cap C/2+((D.filter (fun s => charge s C)).card+1:ℝ)*width
  have within (D : Finset S) (sub : D⊆sites) (C : Face) (hc : C∈tests) : slack D C≤cap C := by
    have count := card_le_card (filter_subset_filter (fun s => charge s C) sub)
    have rise := mul_le_mul_of_nonneg_right (add_le_add_right (Nat.cast_le (α:=ℝ).mpr count) 1) (Nat.cast_nonneg width (α:=ℝ))
    dsimp [slack];linarith only [rise,sources C hc]
  have go (D : Finset S) (sub : D⊆sites) :
      ∃ J : S→Finset Face,(∀ s∈D,ok s (J s)) ∧
        (D : Set S).PairwiseDisjoint J ∧ (∀ e∈D.biUnion J,valid e) ∧
        ∀ C∈tests,(degree (D.biUnion J) C:ℝ)≤slack D C := by
    induction D using Finset.induction_on with
    | empty =>
      refine ⟨fun _ => ∅,by simp,by simp,by simp,?_⟩
      intro C hc
      have hp := sources C hc
      have pos : 0≤(((sites.filter (fun s => charge s C)).card:ℝ)+1)*width := by positivity
      simp [degree,slack];linarith
    | @insert s D fresh ih =>
      have part := (insert_subset_iff.mp sub).2
      obtain ⟨J,correct,apart,good,before⟩ := ih part
      let W := D.biUnion J
      obtain ⟨next,yes,nGood,small,sep,peak⟩ := place s ((insert_subset_iff.mp sub).1) W good (fun C h => (before C h).trans (within D part C h))
      let F (i : S) := if i=s then next else J i
      have old (i) (hi : i∈D) : F i=J i := ite_eq_right (show i≠s from fun h => fresh (h ▸ hi))
      have batch : (insert s D).biUnion F=next∪W := by
        rw [biUnion_insert];simp only [F,ite_eq_left rfl]
        congr 1;apply biUnion_congr rfl old
      refine ⟨F,?_,?_,?_,?_⟩
      · intro i hi;rcases mem_insert.mp hi with rfl|hi
        · simpa [F] using yes
        · rw [old i hi];exact correct i hi
      · intro i hi j hj ne
        change i∈insert s D at hi;change j∈insert s D at hj
        by_cases is : i=s
        · subst i
          have out := (mem_insert.mp hj).resolve_left ne.symm
          change Disjoint (F s) (F j)
          rw [old j out,show F s=next from ite_eq_left rfl]
          exact sep.mono_right (subset_biUnion_of_mem J out)
        · have ino := (mem_insert.mp hi).resolve_left is
          by_cases js : j=s
          · subst j
            change Disjoint (F i) (F s)
            rw [old i ino,show F s=next from ite_eq_left rfl]
            exact sep.symm.mono_left (subset_biUnion_of_mem J ino)
          · have jno := (mem_insert.mp hj).resolve_left js
            change Disjoint (F i) (F j);rw [old i ino,old j jno];exact apart ino jno ne
      · rw [batch];intro e he;exact (mem_union.mp he).elim (nGood e) (good e)
      · intro C hc
        rw [batch]
        have split : degree (next∪W) C≤degree W C+next.card := by
          unfold degree;rw [filter_union]
          exact (card_union_le ..).trans ((Nat.add_le_add_right (card_filter_le ..) _).trans_eq (add_comm ..))
        have h := before C hc
        have add : (degree (next∪W) C:ℝ)≤(degree W C:ℝ)+width := by exact_mod_cast split.trans (Nat.add_le_add_left small _)
        by_cases charged : charge s C
        · have eq : slack (insert s D) C=slack D C+width := by
            simp [slack,filter_insert,charged,card_insert_of_notMem,fresh];ring
          rw [eq];exact add.trans (add_le_add h (le_refl _))
        · have eq : slack (insert s D) C=slack D C := by simp [slack,filter_insert,charged]
          rw [eq]
          by_cases hit : ∃e∈next,C⊆e
          · obtain ⟨e,he,inc⟩ := hit
            have smaller := peak e he C hc inc charged
            dsimp [slack]
            have nonneg : 0≤((D.filter (fun s => charge s C)).card:ℝ)*width := by positivity
            linarith
          · have no : next.filter (C⊆·)=∅ := eq_empty_iff_forall_notMem.mpr (fun e he => hit ⟨e,(mem_filter.mp he).1,(mem_filter.mp he).2⟩)
            simpa [degree,filter_union,no] using h
  obtain ⟨J,ok,apart,legal,load⟩ := go sites Subset.rfl
  exact ⟨J,ok,apart,legal,fun C h => (load C h).trans (within sites Subset.rfl C h)⟩

end DesignThresholds.PartiteList
