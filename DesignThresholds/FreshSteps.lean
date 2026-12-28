module

public import DesignThresholds.Monotone

@[expose] public section

/-! History-dependent failures with fresh Bernoulli coordinates at each step.
The exponential moment of the number of failures gives an alternative to applying
Azuma to the logarithmic loss in §5. -/
noncomputable section
namespace DesignThresholds.Bernoulli

variable {E S : Type*} [DecidableEq E]

theorem expect_congr {Q : Finset E} (p : ℝ) {X Y : Finset E → ℝ}
    (heq : ∀ H ⊆ Q, X H = Y H) : expect Q p X = expect Q p Y :=
  Finset.sum_congr rfl (fun H hH => congrArg (weight Q H p * ·) (heq H (Finset.mem_powerset.mp hH)))

/-- Split the actual Bernoulli product law into two disjoint coordinate sets. -/
theorem expect_union (A B : Finset E) (hd : Disjoint A B) (p : ℝ) (X : Finset E → ℝ) :
    expect (A ∪ B) p X = expect A p (fun H => expect B p (fun K => X (H ∪ K))) := by
  induction A using Finset.induction_on generalizing X with
  | empty => simp [expect, weight]
  | @insert e A he ih =>
    have hn : e ∉ A ∪ B := fun h => (Finset.mem_union.mp h).elim he
      (Finset.disjoint_left.mp hd (Finset.mem_insert_self _ _))
    have hd' : Disjoint A B := Finset.disjoint_left.mpr fun {_} hA hB =>
      Finset.disjoint_left.mp hd (Finset.mem_insert_of_mem hA) hB
    rw [Finset.insert_union, expect_insert hn, expect_insert he, ih hd' X,
      ih hd' (fun K => X (insert e K))]
    simp [Finset.insert_union]

theorem prob_mono_universe {A B : Finset E} (sub : A ⊆ B) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {event : Finset E → Prop} (mono : ∀ H K, H ⊆ K → event H → event K) :
    prob A p event ≤ prob B p event := by
  classical
  rw [← Finset.union_sdiff_of_subset sub, ← expect_indicator, ← expect_indicator,
    expect_union A (B \ A) Finset.disjoint_sdiff]
  apply expect_mono A hp hp'
  intro H _
  rw [← expect_const (B \ A) p (if event H then 1 else 0)]
  apply expect_mono _ hp hp'
  intro K _
  by_cases h : event H
  · simp [h, mono H (H ∪ K) Finset.subset_union_left h]
  · simp [h]; positivity

theorem prob_not (Q : Finset E) (p : ℝ) (event : Finset E → Prop) :
    prob Q p (fun H => ¬ event H) = 1 - prob Q p event := by
  classical
  have hi : (fun H => if ¬ event H then (1:ℝ) else 0) =
      (fun H => 1 - if event H then (1:ℝ) else 0) := by
    funext H
    by_cases h : event H <;> simp [h]
  rw [← expect_indicator, hi, expect_sub, expect_const, expect_indicator]

/-- A test sees the state after earlier slots and the sample in the present slot.
State updates may use this same information. -/
structure Trial (E S : Type*) where
  pool : Finset E
  fails : S → Finset E → Prop
  advance : S → Finset E → S

namespace Trial

def pools : List (Trial E S) → Finset E
  | [] => ∅
  | t :: rest => t.pool ∪ pools rest

/-- Distinct steps use disjoint physical symbols. -/
def fresh : List (Trial E S) → Prop
  | [] => True
  | t :: rest => Disjoint t.pool (pools rest) ∧ fresh rest

/-- Count failures using the restrictions of one global retained set H. -/
def badCount (steps : List (Trial E S)) (s : S) (H : Finset E) : ℕ := by
  classical
  exact match steps with
  | [] => 0
  | t :: rest =>
    (if t.fails s (H ∩ t.pool) then 1 else 0) + badCount rest (t.advance s (H ∩ t.pool)) H

/-- Bounds are required only on histories reachable by earlier exposures. -/
def conditional (p δ : ℝ) : List (Trial E S) → S → Prop
  | [], _ => True
  | t :: rest, s => prob t.pool p (t.fails s) ≤ δ ∧
      ∀ B ⊆ t.pool, conditional p δ rest (t.advance s B)

private theorem count_outside {steps : List (Trial E S)} {F : Finset E}
    (hd : Disjoint F (pools steps)) (s : S) (H : Finset E) :
    badCount steps s (F ∪ H) = badCount steps s H := by
  classical
  induction steps generalizing s with
  | nil => rfl
  | cons t rest ih =>
    obtain ⟨ht, hr⟩ := Finset.disjoint_union_right.mp hd
    simp only [badCount, Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp ht,
      Finset.empty_union, ih hr]

/-- The conditional probability bound at each history controls the exponential
moment of all failures in a single product sample. -/
theorem failure_moment (steps : List (Trial E S)) (s : S) {p δ : ℝ} (hp : 0 ≤ p)
    (hp' : p ≤ 1) (hδ : 0 ≤ δ) (disj : fresh steps) (h : conditional p δ steps s) :
    expect (pools steps) p (fun H => (2 : ℝ) ^ badCount steps s H) ≤ (1+δ)^steps.length := by
  classical
  induction steps generalizing s with
  | nil => simp [pools, badCount, expect, weight]
  | cons t rest ih =>
    change expect (t.pool ∪ pools rest) p _ ≤ _
    obtain ⟨hd, hrest⟩ := disj
    rw [expect_union _ _ hd, List.length_cons, pow_succ]
    let c := (1+δ)^rest.length
    let factor := fun B => if t.fails s B then (2:ℝ) else 1
    have hc : 0 ≤ c := pow_nonneg (by linarith) _
    have outer (B : Finset E) (hb : B ⊆ t.pool) :
        expect (pools rest) p (fun K => (2:ℝ)^badCount (t::rest) s (B∪K)) ≤ c*factor B := by
      have hB : Disjoint B (pools rest) := Finset.disjoint_left.mpr fun {_} hx =>
        Finset.disjoint_left.mp hd (hb hx)
      have point (K : Finset E) (hk : K ⊆ pools rest) :
          (2:ℝ)^badCount (t::rest) s (B∪K) = factor B * 2^badCount rest (t.advance s B) K := by
        have hK : Disjoint K t.pool := Finset.disjoint_left.mpr (fun {_} hx hy =>
          Finset.disjoint_left.mp hd hy (hk hx))
        have hcut : (B ∪ K) ∩ t.pool = B := by
          rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hb,
            Finset.disjoint_iff_inter_eq_empty.mp hK, Finset.union_empty]
        simp only [badCount, hcut, pow_add, count_outside hB]
        by_cases fail : t.fails s B <;> simp [factor, fail]
      rw [expect_congr p point, expect_const_mul, mul_comm c]
      apply mul_le_mul_of_nonneg_left (ih _ hrest (h.2 B hb))
      dsimp [factor]
      split_ifs <;> norm_num
    apply (expect_mono t.pool hp hp' outer).trans
    rw [expect_const_mul]
    have eq (B : Finset E) : factor B = 1 + (if t.fails s B then 1 else 0) := by
      by_cases fail : t.fails s B <;> simp [factor, fail]
      norm_num
    rw [funext eq]
    rw [expect_add, expect_const, expect_indicator]
    exact mul_le_mul_of_nonneg_left (add_le_add_right h.1 _) hc

/-- A division-free, finite exponential tail for the count of adaptive failures. -/
theorem failure_tail (steps : List (Trial E S)) (s : S) {p δ : ℝ} (hp : 0 ≤ p)
    (hp' : p ≤ 1) (hδ : 0 ≤ δ) (disj : fresh steps) (h : conditional p δ steps s) (k : ℕ) :
    (2:ℝ)^k * prob (pools steps) p (fun H => k ≤ badCount steps s H) ≤ (1+δ)^steps.length :=
  (event_bound _ hp hp' _ (fun H => (2:ℝ)^badCount steps s H) _ (fun _ _ => by positivity)
    (fun _ _ hk => pow_le_pow_right₀ (by norm_num) hk)).trans (failure_moment steps s hp hp' hδ disj h)

end Trial
end DesignThresholds.Bernoulli
