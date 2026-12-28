module

public import DesignThresholds.Shared.GreedyCount
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Finite concentration for an adapted observable on the stopped greedy matching
experiment in §5. The state can include the entire past and a stopping flag.
After the live set becomes empty no further increments are charged. -/
noncomputable section
namespace DesignThresholds.Shared.Greedy

variable {S E V : Type*} [DecidableEq E] [DecidableEq V] (bd : E → Finset V)

/-- A statistic of outcomes of the stopped uniform greedy law. -/
def historyExpect (H : Finset E) (u : ℕ) (f : List E → ℝ) : ℝ :=
  ∑ l ∈ histories bd H u, historyWeight bd H l * f l

/-- Conditional first-pick law for arbitrary outcome statistics. -/
theorem historyExpect_succ {H : Finset E} (live : H.Nonempty) (u : ℕ) (f : List E → ℝ) :
    historyExpect bd H (u+1) f =
      (H.card:ℝ)⁻¹ * ∑ e ∈ H, historyExpect bd (afterPick bd H e) u (fun l => f (e::l)) := by
  classical
  unfold historyExpect
  rw [histories, ite_eq_left live, Finset.sum_biUnion, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro e he
    rw [Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    simp [historyWeight, he, mul_assoc]
  · intro e _ f _ hne
    apply Finset.disjoint_left.mpr
    intro l he hf
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b, _, eq⟩ := Finset.mem_image.mp hf
    exact hne (List.cons.inj eq).1.symm

/-- Sum the observed increments in chronological order, updating the history state
and the actual set of surviving edges after each pick. -/
def cumulative (next : S → Finset E → E → S) (X : S → Finset E → E → ℝ)
    (s : S) (H : Finset E) : List E → ℝ
  | [] => 0
  | e::l => X s H e + cumulative next X (next s H e) (afterPick bd H e) l

omit [DecidableEq E] in
private theorem conditional_mgf (H : Finset E) (x : E → ℝ) (t v : ℝ)
    (centered : ∑ e ∈ H, x e = 0) (variance : ∑ e ∈ H, x e ^ 2 ≤ H.card * v)
    (bounded : ∀ e ∈ H, |t*x e| ≤ 1) :
    ∑ e ∈ H, Real.exp (t*x e) ≤ H.card * Real.exp (t^2 * v) := by
  have point (e : E) (he : e ∈ H) : Real.exp (t*x e) ≤ 1 + t*x e + t^2*(x e)^2 := by
    have h := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (bounded e he))
    linarith only [h]
  have total := Finset.sum_le_sum point
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    centered, mul_zero, add_zero] at total
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at total
  have hvar := mul_le_mul_of_nonneg_left variance (sq_nonneg t)
  have hexp := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t^2*v)) (Nat.cast_nonneg H.card)
  linarith only [total, hvar, hexp]

/-- Uniform local moment hypotheses are required only on the invariant of reachable
states. Negative t yields the lower-tail version. -/
structure MomentConditions (next : S → Finset E → E → S) (X : S → Finset E → E → ℝ)
    (Inv : S → Finset E → Prop) (t v : ℝ) : Prop where
  preserve : ∀ s H, Inv s H → ∀ e ∈ H, Inv (next s H e) (afterPick bd H e)
  centered : ∀ s H, Inv s H → ∑ e ∈ H, X s H e = 0
  variance : ∀ s H, Inv s H → ∑ e ∈ H, (X s H e)^2 ≤ H.card * v
  bounded : ∀ s H, Inv s H → ∀ e ∈ H, |t * X s H e| ≤ 1

/-- Exponential moment bound on the actual normalized stopped-history distribution. -/
theorem history_mgf {next : S → Finset E → E → S} {X : S → Finset E → E → ℝ}
    {Inv : S → Finset E → Prop} {t v : ℝ} (hv : 0 ≤ v)
    (localBounds : MomentConditions bd next X Inv t v)
    {s : S} {H : Finset E} (initial : Inv s H) (u : ℕ) :
    historyExpect bd H u (fun l => Real.exp (t * cumulative bd next X s H l)) ≤
      Real.exp (u * t^2 * v) := by
  classical
  induction u generalizing s H with
  | zero => simp [historyExpect, histories, historyWeight, cumulative]
  | succ u ih =>
    by_cases live : H.Nonempty
    · rw [historyExpect_succ bd live]
      let C := Real.exp ((u:ℝ)*t^2*v)
      have head (e : E) (he : e ∈ H) :
          historyExpect bd (afterPick bd H e) u (fun l => Real.exp (t * cumulative bd next X s H (e::l))) ≤
            Real.exp (t * X s H e) * C := by
        have h := ih (localBounds.preserve s H initial e he)
        apply le_trans _ (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
        apply le_of_eq
        unfold historyExpect
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        simp only [cumulative, mul_add, Real.exp_add, mul_left_comm]
      have oneStep := conditional_mgf H (X s H) t v (localBounds.centered s H initial)
        (localBounds.variance s H initial) (localBounds.bounded s H initial)
      have hsum := Finset.sum_le_sum head
      rw [← Finset.sum_mul] at hsum
      have pos : 0 < (H.card:ℝ) := Nat.cast_pos.mpr live.card_pos
      have hcancel : (H.card:ℝ)⁻¹ * H.card = 1 := inv_mul_cancel₀ pos.ne'
      calc
        _ ≤ (H.card:ℝ)⁻¹ * (H.card * Real.exp (t^2*v) * C) :=
          mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_right oneStep (Real.exp_pos _).le))
            (inv_nonneg.mpr pos.le)
        _ = Real.exp (t^2*v) * C := by rw [← mul_assoc, ← mul_assoc, hcancel, one_mul]
        _ = _ := by
          unfold C
          rw [← Real.exp_add, Nat.cast_succ]
          congr 1
          ring
    · simp only [historyExpect, histories, ite_eq_right live, Finset.sum_singleton, historyWeight,
        cumulative, mul_zero, Real.exp_zero, mul_one]
      exact Real.one_le_exp (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) hv)

/-- Exponential upper tail for every finite horizon, including histories that stop
early. A legal adaptive stop can be encoded by zeroing X in the stopped state. -/
theorem history_tail {next : S → Finset E → E → S} {X : S → Finset E → E → ℝ}
    {Inv : S → Finset E → Prop} {t v : ℝ} (hv : 0 ≤ v)
    (localBounds : MomentConditions bd next X Inv t v)
    {s : S} {H : Finset E} (initial : Inv s H) (u : ℕ) (z : ℝ) :
    ∑ l ∈ (histories bd H u).filter (fun l => z ≤ t*cumulative bd next X s H l), historyWeight bd H l ≤
      Real.exp (u*t^2*v-z) := by
  classical
  apply le_of_mul_le_mul_left (a := Real.exp z) _ (Real.exp_pos z)
  rw [← Real.exp_add, show z+((u:ℝ)*t^2*v-z) = u*t^2*v by ring]
  apply le_trans _ (history_mgf bd hv localBounds initial u)
  rw [Finset.sum_filter, Finset.mul_sum, historyExpect]
  apply Finset.sum_le_sum
  intro l _
  split_ifs with bad
  · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr bad) (historyWeight_nonneg bd H l)).trans_eq (mul_comm _ _)
  · simp [mul_nonneg (historyWeight_nonneg bd H l) (Real.exp_pos _).le]

end DesignThresholds.Shared.Greedy
