module

public import Mathlib.Data.Nat.Choose.Bounds

public import DesignThresholds.Closure
public import DesignThresholds.BulkExtensions

@[expose] public section

/-! Turn an actual closing log into the cascade count, including a possible
first empty deletion and a batch of retirements added since the last closure. -/
noncomputable section
namespace DesignThresholds.Cascade
open Finset
open scoped Classical

variable {V : Type} [DecidableEq V]

def levels (h : ℕ) (R T : Finset (Finset V)) (j : ℕ) :=
  if j=h+1 then T else R.filter (fun S => S.card=j)

theorem levels_insert {h : ℕ} (R T : Finset (Finset V)) (S : Finset V) (rank:S.card≤h) :
    levels h (insert S R) T = record (levels h R T) S.card S := by
  funext j
  by_cases eq : j=S.card
  · subst j
    have ne : S.card≠h+1 := by omega
    simp [levels,record,ne,filter_insert]
  · have ne : S.card≠j := Ne.symm eq
    simp [levels,record,eq,ne,filter_insert]

theorem levels_retire {h : ℕ} (R T : Finset (Finset V)) (S : Finset V) :
    levels h R (insert S T) = record (levels h R T) (h+1) S := by
  funext j
  by_cases eq : j=h+1
  · subst j; simp [levels,record]
  · simp [levels,record,eq]

/-- Incorporate every initial minimal hole at its own rank. -/
theorem initial_prefix {n h : ℕ} {κ χ : ℝ} (init : Finset (Finset V))
    (ex : ℕ→Finset (Finset V)) (size : ∀ S∈init,S.card≤h) (pay : ∀ S∈init,S∈ex S.card) :
    Prefix (h+1) n (fun j => if j=h then χ else κ) ex (levels h init ∅) := by
  induction init using Finset.induction_on with
  | empty =>
    rw [show levels h (∅ : Finset (Finset V)) ∅=(fun _ => ∅) by funext j; simp [levels]]
    exact (Prefix.start (V:=V) (r:=h+1) (n:=(n:ℝ))
      (threshold:=fun j => if j=h then χ else κ) (exceptional:=ex))
  | @insert S R out ih =>
    have sz := size S (mem_insert_self ..)
    rw [levels_insert R _ S sz]
    exact .other (ih (fun t ht => size t (mem_insert_of_mem ht)) (fun t ht => pay t (mem_insert_of_mem ht)))
      (by omega) rfl (pay S (mem_insert_self ..))

theorem retire_batch {n h : ℕ} {κ χ : ℝ} (ex : ℕ→Finset (Finset V)) (R old new : Finset (Finset V))
    (pre : Prefix (h+1) n (fun j => if j=h then χ else κ) ex (levels h R old))
    (rank : ∀ f∈new,f.card=h+1) :
    Prefix (h+1) n (fun j => if j=h then χ else κ) ex (levels h R (old∪new)) := by
  induction new using Finset.induction_on with
  | empty => simpa using pre
  | @insert f T _ ih =>
    rw [union_insert,levels_retire]
    exact .retire (ih (fun t ht => rank t (mem_insert_of_mem ht))) (rank f (mem_insert_self ..))

namespace Closing
variable {n h : ℕ} (D : Closing n h V)

/-- Only overload and damage use the exceptional-set budget. Both are
charged to their recorded rank at the actual time they were tested. -/
theorem Run.cascade_prefix {R log Z} (run : D.Run R log Z) (ex : ℕ→Finset (Finset V))
    (pre : Prefix (h+1) n (fun j => if j=h then D.χ else D.κ) ex (levels h R D.retired))
    (over : ∀ S, (h+1,S)∈log → S∈ex S.card)
    (damage : ∀ S, (h+2,S)∈log → S∈ex S.card) :
    Prefix (h+1) n (fun j => if j=h then D.χ else D.κ) ex (levels h Z D.retired) := by
  induction run with
  | nil => exact pre
  | @cons R j S log Z step rest ih =>
    apply ih _ (fun t ht => over t (List.mem_cons_of_mem _ ht)) (fun t ht => damage t (List.mem_cons_of_mem _ ht))
    rw [levels_insert _ _ _ step.reason.1]
    rcases step.reason.2.2 with ⟨_,lt,test⟩|⟨_,sz,test⟩|⟨eq,_⟩|⟨eq,_,_⟩
    · apply Prefix.triggered pre (by omega) rfl
      rw [ite_eq_right lt.ne,levels,ite_eq_right (show S.card+1≠h+1 by omega)]
      simpa [extensionLoad,filter_filter] using test
    · apply Prefix.triggered pre (by omega) rfl
      simpa only [sz,ite_true,levels,degree] using test.le
    · exact Prefix.other pre (Nat.lt_succ_of_le step.reason.1) rfl (over S (eq ▸ List.mem_cons_self))
    · exact Prefix.other pre (Nat.lt_succ_of_le step.reason.1) rfl (damage S (eq ▸ List.mem_cons_self))

end Closing

/-- The initial exceptional contribution at every level is at most ζ n^j,
including zero at the empty level. -/
theorem initial_level_count {n q r lam j : ℕ} {ζ : ℝ} (non : 0≤ζ)
    {O : Set (LowerSet n)} {m : LowerSet n→ℕ} {Z : Finset (LowerSet n)}
    (data : Robust.Instance (ordinary n) {univ} q r lam n ζ O m Z) :
    (((initialHoles (ordinary n) O r).filter (fun S => S.card=j)).card:ℝ)≤ζ*(n:ℝ)^j := by
  let R := initialHoles (ordinary n) O r
  let atRank := R.filter (fun S => S.card=j)
  cases j with
  | zero =>
    have eq : atRank=∅ := eq_empty_iff_forall_notMem.mpr (by
      intro S hs
      obtain ⟨mem,sz⟩ := mem_filter.mp hs
      rw [card_eq_zero.mp sz] at mem
      exact (mem_filter.mp mem).2.2.2.1 data.empty_good)
    change (atRank.card:ℝ)≤_
    simp [eq,non]
  | succ j =>
    let children (T : LowerSet n) := R.filter (fun S => S.card=T.card+1 ∧ T⊆S)
    have sub : atRank⊆(ordinary n j).biUnion children := by
      intro S hs
      obtain ⟨mem,sz⟩ := mem_filter.mp hs
      obtain ⟨T,part,sized⟩ := exists_subset_card_eq (s:=S) (show j≤S.card by omega)
      exact mem_biUnion.mpr ⟨T,mem_ordinary.mpr sized,mem_filter.mpr ⟨mem,by omega,part⟩⟩
    have cnt := Nat.cast_le (α:=ℝ).mpr ((card_le_card sub).trans (card_biUnion_le ..))
    rw [Nat.cast_sum] at cnt
    have one (T : LowerSet n) : ((children T).card:ℝ)≤ζ*n := by
      simpa [children,R] using initial_hole_load data (fun v => ⟨univ,mem_singleton_self _,mem_univ v⟩) non T
    apply cnt.trans ((sum_le_sum (fun T _ => one T)).trans _)
    rw [sum_const,nsmul_eq_mul,card_ordinary,pow_succ]
    have le : (n.choose j:ℝ)≤(n:ℝ)^j := by exact_mod_cast Nat.choose_le_pow n j
    linarith only [mul_le_mul_of_nonneg_right le (mul_nonneg non (Nat.cast_nonneg n))]
end DesignThresholds.Cascade
