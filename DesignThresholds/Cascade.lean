module

public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Finite incidence accounting for a prefix of the closing procedure in §8. -/

namespace DesignThresholds.Cascade

variable {V : Type*} [DecidableEq V]

/-- Append a record at one level; previously recorded sets persist. -/
def record (B : ℕ → Finset (Finset V)) (j : ℕ) (S : Finset V) :=
  Function.update B j (insert S (B j))

private theorem mem_record {B : ℕ → Finset (Finset V)} {i j : ℕ} {S X : Finset V} :
    X ∈ record B j S i ↔ X ∈ B i ∨ (i = j ∧ X = S) := by
  by_cases h : i = j
  · subst i; simp [record, or_comm]
  · simp [record, h]

/-- `B r` records retirements. Below `r`, the exceptional lists contain minimal input holes,
overloaded sets and damage deletions. They can be chosen after a history is known.
First-rule and retirement-triggered deletions test the next level *before* the insertion. -/
inductive Prefix (r : ℕ) (n : ℝ) (threshold : ℕ → ℝ) (exceptional : ℕ → Finset (Finset V)) :
    (ℕ → Finset (Finset V)) → Prop
  | start : Prefix r n threshold exceptional (fun _ => ∅)
  | retire {B S} : Prefix r n threshold exceptional B → S.card = r →
      Prefix r n threshold exceptional (record B r S)
  | other {B j S} : Prefix r n threshold exceptional B → j < r → S.card = j → S ∈ exceptional j →
      Prefix r n threshold exceptional (record B j S)
  | triggered {B j S} : Prefix r n threshold exceptional B → j < r → S.card = j →
      threshold j * n ≤ (((B (j+1)).filter (S ⊆ ·)).card : ℝ) →
      Prefix r n threshold exceptional (record B j S)

private theorem Prefix.certificate {r n threshold exceptional B}
    (h : Prefix (V := V) r n threshold exceptional B) :
    (∀ j S, S ∈ B j → S.card = j) ∧ ∀ j < r, ∀ S ∈ B j, S ∉ exceptional j →
      threshold j * n ≤ (((B (j+1)).filter (S ⊆ ·)).card : ℝ) := by
  have extend {B : ℕ → Finset (Finset V)} {i : ℕ} {X : Finset V}
      (ih : (∀ j S, S ∈ B j → S.card = j) ∧ ∀ j < r, ∀ S ∈ B j, S ∉ exceptional j →
        threshold j * n ≤ (((B (j+1)).filter (S ⊆ ·)).card : ℝ))
      (hx : X.card = i) (fresh : i < r → X ∉ exceptional i →
        threshold i * n ≤ (((B (i+1)).filter (X ⊆ ·)).card : ℝ)) :
      (∀ j S, S ∈ record B i X j → S.card = j) ∧ ∀ j < r, ∀ S ∈ record B i X j, S ∉ exceptional j →
        threshold j * n ≤ ((((record B i X (j+1)).filter (S ⊆ ·)).card) : ℝ) := by
    constructor
    · intro j S hs
      rcases mem_record.mp hs with h | ⟨rfl,rfl⟩
      · exact ih.1 j S h
      · exact hx
    · intro j hj S hs hne
      have mono : ((B (j+1)).filter (S ⊆ ·)) ⊆ ((record B i X (j+1)).filter (S ⊆ ·)) := by
        intro Y hy
        obtain ⟨hy, hsy⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨mem_record.mpr (.inl hy), hsy⟩
      apply le_trans _ (Nat.cast_le.mpr (Finset.card_le_card mono))
      rcases mem_record.mp hs with h | ⟨rfl,rfl⟩
      · exact ih.2 j hj S h hne
      · exact fresh hj hne
  induction h with
  | start => simp
  | retire _ hx ih => exact extend ih hx (by omega)
  | other _ _ hx he ih => exact extend ih hx (fun _ h => (h he).elim)
  | triggered _ _ hx test ih => exact extend ih hx (fun _ _ => test)

/-- At most `j+1` distinct recorded `j`-sets can charge any recorded `(j+1)`-set. -/
theorem trigger_charge {r n threshold exceptional B} (h : Prefix (V := V) r n threshold exceptional B)
    {j : ℕ} (hj : j < r) :
    ((B j \ exceptional j).card : ℝ) * (threshold j * n) ≤ (B (j+1)).card * ((j : ℝ)+1) := by
  classical
  obtain ⟨sizes, enough⟩ := h.certificate
  have H := Finset.card_nsmul_le_card_nsmul (s := B j \ exceptional j) (t := B (j+1))
    (fun S T => S ⊆ T) (m := threshold j * n) (n := ((j+1 : ℕ) : ℝ))
    (fun S hs => enough j hj S (Finset.mem_sdiff.mp hs).1 (Finset.mem_sdiff.mp hs).2) (by
      intro T ht
      have sub : (B j \ exceptional j).bipartiteBelow (fun S T => S ⊆ T) T ⊆ T.powersetCard j := by
        intro S hs
        obtain ⟨hs, hst⟩ := Finset.mem_filter.mp hs
        exact Finset.mem_powersetCard.mpr ⟨hst, sizes j S (Finset.mem_sdiff.mp hs).1⟩
      have hh := Finset.card_le_card sub
      rw [Finset.card_powersetCard, sizes (j+1) T ht, Nat.choose_succ_self_right] at hh
      exact_mod_cast hh)
  simpa [nsmul_eq_mul] using H

/-- The multiplier through levels *strictly* below `j`. With threshold `κ` for `i+1<r` and
`χ` at `i+1=r`, only the terminal retirement contribution carries a factor `1/χ`. -/
noncomputable def multiplier (threshold : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∏ i ∈ Finset.range j, (((i : ℝ)+1)/threshold i)

/-- Complete finite cascade over all levels, including `r=1`. The bound holds for every
prefix, including a proposed first insertion of the empty set. -/
theorem cascade_bound {r n threshold exceptional B} (h : Prefix (V := V) r n threshold exceptional B)
    (hn : 0 < n) (hθ : ∀ j < r, 0 < threshold j) :
    ((B 0).card : ℝ) ≤ (∑ j ∈ Finset.range r, multiplier threshold j * (exceptional j).card / n^j) +
      multiplier threshold r * (B r).card / n^r := by
  classical
  have step (j : ℕ) (hj : j < r) :
      multiplier threshold j * (B j).card / n^j ≤ multiplier threshold j * (exceptional j).card / n^j +
        multiplier threshold (j+1) * (B (j+1)).card / n^(j+1) := by
    have split : (B j).card ≤ (exceptional j).card + (B j \ exceptional j).card := by
      have hcard := Finset.card_sdiff_add_card (B j) (exceptional j)
      have hsub := Finset.card_le_card (Finset.subset_union_left (s₂ := exceptional j) : B j ⊆ _)
      omega
    have hs : ((B j).card : ℝ) ≤ (exceptional j).card + ((B j \ exceptional j).card : ℝ) := by exact_mod_cast split
    have inc := trigger_charge h hj
    have ht := hθ j hj
    have hw : 0 ≤ multiplier threshold j := Finset.prod_nonneg (fun i hi =>
      div_nonneg (by positivity) (hθ i ((Finset.mem_range.mp hi).trans hj)).le)
    have hx : ((B j).card : ℝ) ≤ (exceptional j).card + (B (j+1)).card * ((j : ℝ)+1) / (threshold j*n) :=
      hs.trans (add_le_add_right ((le_div_iff₀ (mul_pos ht hn)).mpr inc) _)
    have scaled := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx hw) (pow_nonneg hn.le j)
    convert scaled using 1
    unfold multiplier
    rw [Finset.prod_range_succ, pow_succ]
    field_simp
  have sum_bound (k : ℕ) (hk : k ≤ r) :
      ((B 0).card : ℝ) ≤ (∑ j ∈ Finset.range k, multiplier threshold j * (exceptional j).card / n^j) +
        multiplier threshold k * (B k).card / n^k := by
    induction k with
    | zero => simp [multiplier]
    | succ k ih =>
      rw [Finset.sum_range_succ, add_assoc]
      exact (ih (by omega)).trans (add_le_add_right (step k (by omega)) _)
  exact sum_bound r le_rfl

/-- Specialization to the closing rules at rank `k+1`. The retirement denominator `χ`
occurs only in the last term, even when the exceptional sets are chosen adaptively. -/
theorem cascade_two_thresholds {k : ℕ} {n κ χ : ℝ} {exceptional B}
    (h : Prefix (V := V) (k+1) n (fun j => if j = k then χ else κ) exceptional B)
    (hn : 0 < n) (hκ : 0 < κ) (hχ : 0 < χ) :
    ((B 0).card : ℝ) ≤ (∑ j ∈ Finset.range (k+1), (j.factorial : ℝ)/κ^j * (exceptional j).card / n^j) +
      ((k+1).factorial : ℝ)/(κ^k*χ) * (B (k+1)).card / n^(k+1) := by
  let threshold := fun j : ℕ => if j = k then χ else κ
  have hsmall (j : ℕ) (hj : j ≤ k) : multiplier threshold j = (j.factorial : ℝ)/κ^j := by
    induction j with
    | zero => simp [multiplier]
    | succ j ih =>
      rw [multiplier, Finset.prod_range_succ, ← multiplier, ih (by omega)]
      simp only [threshold, ite_eq_right (by omega : j ≠ k), Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add_one, pow_succ]
      ring
  have hfinal : multiplier threshold (k+1) = ((k+1).factorial : ℝ)/(κ^k*χ) := by
    rw [multiplier, Finset.prod_range_succ, ← multiplier, hsmall k le_rfl]
    simp only [threshold, if_true, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    ring
  have H := cascade_bound h hn (by intro j hj; split <;> assumption)
  change ((B 0).card : ℝ) ≤ (∑ j ∈ Finset.range (k+1), multiplier threshold j * (exceptional j).card / n^j) +
    multiplier threshold (k+1) * (B (k+1)).card / n^(k+1) at H
  rw [hfinal, Finset.sum_congr rfl (fun j hj => by rw [hsmall j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))])] at H
  exact H

/-- A strict budget below one excludes even the first empty deletion. -/
theorem excludes_empty {r n threshold exceptional B} (h : Prefix (V := V) r n threshold exceptional B)
    (hn : 0 < n) (hθ : ∀ j < r, 0 < threshold j)
    (budget : (∑ j ∈ Finset.range r, multiplier threshold j * (exceptional j).card / n^j) +
      multiplier threshold r * (B r).card / n^r < 1) : ∅ ∉ B 0 := by
  intro he
  have hpos : 1 ≤ ((B 0).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨_, he⟩
  exact (not_lt_of_ge hpos) ((cascade_bound h hn hθ).trans_lt budget)

/-- Count retirements through any prefix. A failed attempt can name one root face; every
other retirement spends `M` bundles of that same face across the whole attempt history. -/
theorem retirement_charge {I : Type*} [DecidableEq I] (attempts failed : Finset I)
    (roots : I → Finset V) (failureFace : I → V) (retired : Finset V) {d M : ℝ} (hM : 0 < M)
    (width : ∀ i ∈ attempts, ((roots i).card : ℝ) ≤ d)
    (reason : ∀ f ∈ retired, f ∈ failed.image failureFace ∨
      M ≤ ((attempts.filter (f ∈ roots ·)).card : ℝ)) :
    (retired.card : ℝ) ≤ failed.card + attempts.card*d/M := by
  classical
  let failedFaces := failed.image failureFace
  let spent := retired \ failedFaces
  have charge := Finset.card_nsmul_le_card_nsmul (s := spent) (t := attempts)
    (fun f i => f ∈ roots i) (m := M) (n := d) (fun f hf =>
      (reason f (Finset.mem_sdiff.mp hf).1).resolve_left (Finset.mem_sdiff.mp hf).2) (by
      intro i hi
      have sub : spent.bipartiteBelow (fun f i => f ∈ roots i) i ⊆ roots i :=
        fun _ h => (Finset.mem_filter.mp h).2
      exact (Nat.cast_le.mpr (Finset.card_le_card sub)).trans (width i hi))
  simp only [nsmul_eq_mul] at charge
  have hc := (le_div_iff₀ hM).mpr charge
  have hcard := Finset.card_sdiff_add_card retired failedFaces
  have hsub := Finset.card_le_card (Finset.subset_union_left (s₂ := failedFaces) : retired ⊆ _)
  have hf : failedFaces.card ≤ failed.card := Finset.card_image_le
  have hs : retired.card ≤ failed.card + spent.card := by dsimp [spent]; omega
  exact (by exact_mod_cast hs : (retired.card : ℝ) ≤ failed.card + spent.card).trans (add_le_add_right hc _)

/-- CONDITIONAL attempt bound at any prefix. The dynamic template estimate supplies
`issuedBound` for all occurrences ever issued, including cancelled and reissued ones. -/
theorem attempt_bound {I O : Type*} [DecidableEq I] [DecidableEq O]
    (attempts failed : Finset I) (roots : I → Finset V) (failureFace : I → V) (retired : Finset V)
    (issued : Finset O) (occ : I → O) {d M c base : ℝ} (hM : 0 < M) (hc : 0 ≤ c)
    (width : ∀ i ∈ attempts, ((roots i).card : ℝ) ≤ d)
    (reason : ∀ f ∈ retired, f ∈ failed.image failureFace ∨ M ≤ ((attempts.filter (f ∈ roots ·)).card : ℝ))
    (tried : ∀ i ∈ attempts, occ i ∈ issued) (once : Set.InjOn occ attempts)
    (issuedBound : (issued.card : ℝ) ≤ base + c*retired.card) (limit : 2*c*d ≤ M) :
    (attempts.card : ℝ) ≤ 2*(base+c*failed.card) := by
  classical
  have hsize : attempts.card ≤ issued.card := by
    rw [← Finset.card_image_of_injOn once]
    exact Finset.card_le_card (Finset.image_subset_iff.mpr tried)
  have hi := (Nat.cast_le.mpr hsize).trans issuedBound
  have ht := mul_le_mul_of_nonneg_left (retirement_charge attempts failed roots failureFace retired hM width reason) hc
  have hr : 2*c*((attempts.card : ℝ)*d/M) ≤ attempts.card := by
    rw [← mul_div_assoc, div_le_iff₀ hM]
    linarith only [mul_le_mul_of_nonneg_left limit (Nat.cast_nonneg attempts.card)]
  linarith only [hi, ht, hr]

end DesignThresholds.Cascade
