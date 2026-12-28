module

public import Mathlib.Data.Nat.Choose.Bounds

public import DesignThresholds.TerminalPivot

@[expose] public section

/-! Chronological precover exposures on one fixed Bernoulli sample.
Each pivot owns the remaining physical blocks which contain it. Bounds may
depend on pivot rank and need hold only after successful preceding steps. -/
noncomputable section
open scoped Classical
namespace DesignThresholds.Precover
open Finset Bernoulli

variable {I E S : Type*} [DecidableEq E]

structure PivotTrial (I E S : Type*) where
  owns : I → E → Prop
  fails : I → S → Finset E → Prop
  advance : I → S → Finset E → S

namespace PivotTrial
variable (T : PivotTrial I E S)

def pool (Q : Finset E) (i : I) : Finset E := Q.filter (T.owns i)

/-- Process the list in its supplied order. A failure stops the experiment. -/
def bad : List I → Finset E → S → Finset E → Prop
  | [], _, _, _ => False
  | i::L, Q, s, H =>
    let A := T.pool Q i
    T.fails i s (H∩A) ∨ bad L (Q \ A) (T.advance i s (H∩A)) (H \ A)

/-- The per-pivot bounds only quantify over successful prefix outcomes. -/
def conditional (p : ℝ) (δ : I→ℝ) : List I → Finset E → S → Prop
  | [], _, _ => True
  | i::L, Q, s =>
    let A := T.pool Q i
    prob A p (T.fails i s) ≤ δ i ∧
      ∀ H⊆A, ¬T.fails i s H → conditional p δ L (Q \ A) (T.advance i s H)

/-- Proof of the union bound on the true physical sample; the failure events
at different pivots may be dependent and have different probabilities. -/
theorem failure_bound (L : List I) (Q : Finset E) (s : S) {p : ℝ} (hp : 0≤p) (hp' : p≤1)
    (δ : I→ℝ) (nonnegative : ∀ i∈L, 0≤δ i) (valid : T.conditional p δ L Q s) :
    prob Q p (T.bad L Q s) ≤ (L.map δ).sum := by
  classical
  induction L generalizing Q s with
  | nil =>
    unfold prob
    rw [Finset.sum_eq_zero (fun H h => False.elim (by simpa [bad] using (Finset.mem_filter.mp h).2))]
    simp
  | cons i L ih =>
    let A := T.pool Q i
    let B := Q \ A
    have partition : A∪B=Q := union_sdiff_of_subset (filter_subset ..)
    have dis : Disjoint A B := disjoint_sdiff
    have tail0 : 0≤(L.map δ).sum := List.sum_nonneg (by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
      exact nonnegative j (List.mem_cons_of_mem _ hj))
    have sums (H : Finset E) (hH : H⊆A) (K : Finset E) (hK : K⊆B) :
        (H∪K)∩A=H ∧ (H∪K) \ A=K := by
      have d : Disjoint K A := disjoint_of_subset_left hK dis.symm
      rw [union_inter_distrib_right,inter_eq_left.mpr hH,disjoint_iff_inter_eq_empty.mp d,union_empty,
        union_sdiff_distrib,sdiff_eq_empty_iff_subset.mpr hH,empty_union,sdiff_eq_self_of_disjoint d]
      exact ⟨rfl,rfl⟩
    have inner (H : Finset E) (hH : H⊆A) :
        expect B p (fun K => if T.bad (i::L) Q s (H∪K) then 1 else 0) ≤
          (if T.fails i s H then 1 else 0)+(L.map δ).sum := by
      by_cases failed : T.fails i s H
      · have eq : expect B p (fun K => if T.bad (i::L) Q s (H∪K) then 1 else 0)=1 := by
          apply (Bernoulli.expect_congr p ?_).trans (Bernoulli.expect_const _ _ 1)
          intro K hK
          apply ite_eq_left
          apply Or.inl
          change T.fails i s ((H∪K)∩A)
          rwa [(sums H hH K hK).1]
        simp [eq,failed,tail0]
      · have eq : expect B p (fun K => if T.bad (i::L) Q s (H∪K) then 1 else 0)=
            prob B p (T.bad L B (T.advance i s H)) := by
          rw [←expect_indicator]
          apply Bernoulli.expect_congr
          intro K hK
          have equiv : T.bad (i::L) Q s (H∪K) ↔ T.bad L B (T.advance i s H) K := by
            change T.fails i s ((H∪K)∩A) ∨ T.bad L B (T.advance i s ((H∪K)∩A)) ((H∪K) \ A) ↔ _
            simp only [(sums H hH K hK).1,(sums H hH K hK).2,failed,false_or]
          simp only [equiv]
        rw [eq,ite_eq_right failed,zero_add]
        exact ih B _ (fun j hj => nonnegative j (List.mem_cons_of_mem _ hj)) (valid.2 H hH failed)
    rw [←expect_indicator]
    conv_lhs => arg 1; rw [←partition]
    rw [expect_union _ _ dis]
    apply (expect_mono A hp hp' inner).trans
    rw [expect_add,expect_indicator,Bernoulli.expect_const,List.map_cons,List.sum_cons]
    exact add_le_add valid.1 le_rfl

/-- After all earlier pivots have been inspected the unassigned coordinates
are precisely those with no earlier owner. -/
def remaining : List I → Finset E → Finset E
  | [],Q => Q
  | i::L,Q => remaining L (Q \ T.pool Q i)

theorem mem_remaining (L : List I) (Q : Finset E) (e : E) :
    e∈T.remaining L Q ↔ e∈Q ∧ ∀ i∈L, ¬T.owns i e := by
  induction L generalizing Q with
  | nil => simp [remaining]
  | cons i L ih =>
    rw [remaining,ih,mem_sdiff,pool,mem_filter]
    simp only [List.mem_cons,forall_eq_or_imp]
    tauto

theorem owns_at (past : List I) (i : I) (Q : Finset E) (e : E) :
    e∈T.pool (T.remaining past Q) i ↔ e∈Q ∧ T.owns i e ∧ ∀ k∈past, ¬T.owns k e := by
  rw [pool,mem_filter,mem_remaining]
  tauto

end PivotTrial

/-- There are at most n^j pivot steps of rank j. The extra exponent above
j exactly pays for all those steps, also for a history-dependent test. -/
theorem ordinary_pivot_failures {n r : ℕ} (hn : 1≤n)
    (T : PivotTrial (Finset (Fin n)) E S) (L : List (Finset (Fin n)))
    (nodup : L.Nodup) (rank : ∀ t∈L, t.card≤r) (Q : Finset E) (s : S)
    {p : ℝ} (hp : 0≤p) (hp' : p≤1) (d C : ℝ) (hc : 0≤C)
    (valid : T.conditional p (fun t => C*Real.exp (-(d+t.card)*Real.log n)) L Q s) :
    prob Q p (T.bad L Q s) ≤ ((r+1:ℕ):ℝ)*C*Real.exp (-d*Real.log n) := by
  classical
  let w (t : Finset (Fin n)) := C*Real.exp (-(d+t.card)*Real.log n)
  have total := T.failure_bound L Q s hp hp' w (fun _ _ => mul_nonneg hc (Real.exp_pos _).le) valid
  rw [←List.sum_toFinset w nodup,←sum_fiberwise_of_maps_to
    (t:=range (r+1)) (g:=(Finset.card : Finset (Fin n)→ℕ))
    (fun t ht => mem_range.mpr (Nat.lt_succ_of_le (rank t (List.mem_toFinset.mp ht))))] at total
  have pos : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have each (j : ℕ) : (∑ t∈L.toFinset.filter (fun t => t.card=j), w t) ≤ C*Real.exp (-d*Real.log n) := by
    let F := L.toFinset.filter (fun t => t.card=j)
    have size : F.card≤n^j := (card_le_card (fun t ht => mem_ordinary.mpr (mem_filter.mp ht).2 :
      F⊆ordinary n j)).trans ((card_ordinary n j).le.trans (Nat.choose_le_pow ..))
    have eq (t : Finset (Fin n)) (ht : t∈F) : w t=C*Real.exp (-(d+j)*Real.log n) := by
      simp only [w,(mem_filter.mp ht).2]
    rw [sum_congr rfl eq,sum_const,nsmul_eq_mul]
    have cap : (F.card:ℝ)≤(n:ℝ)^j := by exact_mod_cast size
    apply (mul_le_mul_of_nonneg_right cap (mul_nonneg hc (Real.exp_pos _).le)).trans_eq
    rw [show -(d+(j:ℝ))*Real.log n= -d*Real.log n - (j:ℝ)*Real.log n by ring,
      Real.exp_sub,Real.exp_natCast_mul,Real.exp_log pos]
    field_simp
  apply total.trans (le_trans (sum_le_sum (fun j _ => each j)) ?_)
  simp [mul_assoc]

end DesignThresholds.Precover
