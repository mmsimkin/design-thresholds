module

public import DesignThresholds.PartiteMarginals

@[expose] public section

/-! Adjacent types suffice for compatibility of all lower marginals. -/
namespace DesignThresholds.Bulk.Partite
open Finset
variable {K V : Type*} [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V]

/-- A fixed lower marginal can be compared along an exchange path between
two r-types; its length is exactly the number of coordinates to be changed. -/
theorem lower_comparison {r : ℕ} (row : Finset K→Tuple K V→ℝ) {δ : ℝ} (dn : 0≤δ)
    (adj : ∀I J : Finset K,I.card=r → J.card=r → (I∩J).card+1=r →
      ∀x,|project (I∩J) (row I) x-project (I∩J) (row J) x|≤δ)
    (I J U : Finset K) (ri : I.card=r) (rj : J.card=r) (ui : U⊆I) (uj : U⊆J) (x : Tuple K V) :
    |project U (row I) x-project U (row J) x|≤((J \ I).card:ℝ)*δ := by
  generalize sizeEq : (J \ I).card=k
  induction k using Nat.strong_induction_on generalizing J with
  | ind k ih =>
    by_cases equal : J=I
    · subst J;rw [sub_self,abs_zero];positivity
    · have hasJ : ¬J⊆I := fun sub => equal (eq_of_subset_of_card_le sub (by omega))
      have hasI : ¬I⊆J := fun sub => equal (eq_of_subset_of_card_le sub (by omega)).symm
      obtain ⟨j,hj⟩ := sdiff_nonempty.mpr hasJ
      obtain ⟨i,hi⟩ := sdiff_nonempty.mpr hasI
      obtain ⟨jJ,jI⟩ := mem_sdiff.mp hj
      obtain ⟨iI,iJ⟩ := mem_sdiff.mp hi
      let T := insert i (J.erase j)
      have notin : i∉J.erase j := fun hit => iJ (mem_of_mem_erase hit)
      have rankT : T.card=r := by dsimp only [T];rw [card_insert_of_notMem notin,card_erase_of_mem jJ];have := card_pos.mpr ⟨j,jJ⟩;omega
      have diff : T \ I=(J \ I).erase j := by dsimp only [T];rw [insert_sdiff_of_mem _ iI,erase_sdiff_comm]
      have stepSize : (T \ I).card+1=k := by rw [diff,card_erase_of_mem hj,←sizeEq]; have := card_pos.mpr ⟨j,hj⟩;omega
      have subT : U⊆T := by
        intro v hv
        exact mem_insert_of_mem (mem_erase.mpr ⟨fun eq=>jI (eq ▸ ui hv),uj hv⟩)
      have interEq : T∩J=J.erase j := by
        ext a
        simp only [T,mem_inter,mem_insert,mem_erase]
        constructor
        · rintro ⟨eq | ok,mem⟩
          · exact (iJ (eq ▸ mem)).elim
          · exact ok
        · intro ok; exact ⟨Or.inr ok,ok.2⟩
      have size : (T∩J).card+1=r := by rw [interEq,card_erase_of_mem jJ];have := card_pos.mpr ⟨j,jJ⟩;omega
      let P := T∩J
      have sub : U∩P=U := inter_eq_left.mpr (subset_inter subT uj)
      have ap := project_abs U (fun y => project P (row T) y-project P (row J) y) (adj T J rankT rj size) x
      rw [project_sub,project_project,project_project,sub] at ap
      have prev := ih _ (by omega : (T \ I).card<k) T rankT subT rfl
      apply (abs_sub_le (project U (row I) x) (project U (row T) x) (project U (row J) x)).trans
      apply (add_le_add prev ap).trans_eq
      rw [←stepSize,Nat.cast_add,Nat.cast_one];ring

/-- On r-local rows the lower comparison applies to the actual cross-marginal
errors in the lift, bounded uniformly by r times the ridge discrepancy. -/
theorem compatible_of_adjacent {r : ℕ} (row : Finset K→Tuple K V→ℝ) {δ : ℝ} (dn : 0≤δ)
    (localRow : ∀I : Finset K, I.card=r → project I (row I)=row I)
    (adj : ∀I J : Finset K,I.card=r → J.card=r → (I∩J).card+1=r →
      ∀x,|project (I∩J) (row I) x-project (I∩J) (row J) x|≤δ)
    (I J : Finset K) (ri : I.card=r) (rj : J.card=r) (x : Tuple K V) :
    |project I (row J) x-project J (row I) x|≤r*δ := by
  have left : project I (row J) x=project (J∩I) (row J) x := by
    rw [inter_comm J I,←project_project,localRow J rj]
  have right : project J (row I) x=project (J∩I) (row I) x := by
    rw [←project_project,localRow I ri]
  rw [left,right]
  apply (lower_comparison row dn adj J I _ rj ri inter_subset_left inter_subset_right x).trans
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card sdiff_subset).trans_eq ri)) dn

end DesignThresholds.Bulk.Partite
