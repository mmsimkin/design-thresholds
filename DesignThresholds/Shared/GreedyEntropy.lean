module

public import DesignThresholds.Shared.GreedyCount
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! Finite branching-product estimate in the initial counting step of Lemma 6. -/
noncomputable section
namespace DesignThresholds.Shared.Greedy

/-- Elementary finite lower factorial bound, including n = 0. -/
theorem log_factorial_lower (n : ℕ) :
    n * Real.log n - n ≤ Real.log (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity)
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
    push_cast
    rcases n with _ | n
    · norm_num
    let x : ℝ := (n:ℝ)+1
    have hx : 0 < x := by dsimp [x]; positivity
    have h := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < x+1) hx)
    rw [Real.log_div (by positivity) hx.ne'] at h
    have hc := mul_le_mul_of_nonneg_left h hx.le
    have eq : x*((x+1)/x-1) = 1 := by field_simp; ring
    rw [eq] at hc
    dsimp [x] at hc
    push_cast at *
    linarith only [ih,hc]

private theorem falling_log (N u : ℕ) (hu : u ≤ N) :
    ∑ j ∈ Finset.range u, Real.log ((N-j : ℕ):ℝ) = Real.log (N.descFactorial u : ℝ) := by
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, Real.log_prod]
  intro j hj
  exact Nat.cast_ne_zero.mpr (by have := Finset.mem_range.mp hj; omega)

/-- All omitted factors in the ascending exhaustion of a host contribute
nonpositive logs. The full sum is at least −N. -/
theorem depletion_sum {N u : ℕ} (hN : 0 < N) (hu : u ≤ N) :
    -(N:ℝ) ≤ ∑ j ∈ Finset.range u, Real.log (((N-j : ℕ):ℝ) / N) := by
  have h : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonpos (Finset.range_mono hu) ?_)
  · have eq (j : ℕ) (hj : j ∈ Finset.range N) :
        Real.log (((N-j : ℕ):ℝ)/N) = Real.log ((N-j : ℕ):ℝ) - Real.log N :=
      Real.log_div (Nat.cast_ne_zero.mpr (by have := Finset.mem_range.mp hj; omega)) h.ne'
    rw [Finset.sum_congr rfl eq, Finset.sum_sub_distrib, falling_log N N le_rfl,
      Nat.descFactorial_self, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    linarith only [log_factorial_lower N]
  · intro j hj _
    apply Real.log_nonpos (by positivity)
    exact (div_le_one h).mpr (by exact_mod_cast Nat.sub_le N j)

/-- The uniform history law and its branching envelope imply the required
entropy loss of at most kN, where k=d−1. The factor A includes any known
relative slack in the live degree, and α is the actual lower mass certificate. -/
theorem initial_entropy_of_branching {E V : Type*} [DecidableEq E] [DecidableEq V]
    (bd : E → Finset V) {H : Finset E} {N u k : ℕ} (hN : 0 < N) (hu : u ≤ N)
    (paths : Finset (List E)) (good : paths ⊆ histories bd H u)
    (lengths : ∀ l ∈ paths, l.length = u) (occupied : ∀ e ∈ H, (bd e).Nonempty)
    {A α : ℝ} (hA : 0 < A) (hα : 0 < α)
    (branch : ∀ l ∈ paths, ∀ j < u,
      A*((N-j:ℕ):ℝ)*(((N-j:ℕ):ℝ)/N)^k ≤ (remaining bd H (l.take j)).card)
    (mass : α ≤ ∑ l ∈ paths, historyWeight bd H l) :
    let F := paths.image List.toFinset
    (∀ M ∈ F, M ⊆ H ∧ M.card = u ∧ Matching bd M) ∧
      u*Real.log A - k*N + Real.log α ≤ Real.log F.card := by
  classical
  let b (j : ℕ) := A*((N-j:ℕ):ℝ)*(((N-j:ℕ):ℝ)/N)^k
  have hNr : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hp (j : ℕ) (hj : j < u) : 0 < ((N-j:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have bp (j : ℕ) (hj : j < u) : 0 < b j :=
    mul_pos (mul_pos hA (hp j hj)) (pow_pos (div_pos (hp j hj) hNr) k)
  obtain ⟨geom, count⟩ := matching_count bd paths good lengths occupied b (fun j hj => (bp j hj).le) branch mass
  refine ⟨geom, ?_⟩
  let F := paths.image List.toFinset
  have hprod := Finset.prod_pos (fun j hj => bp j (Finset.mem_range.mp hj))
  have lhs := mul_pos hα hprod
  have hf : 0 < (F.card:ℝ) := pos_of_mul_pos_right (lhs.trans_le count) (by positivity)
  have logs := Real.log_le_log lhs count
  change Real.log (α * ∏ j ∈ Finset.range u, b j) ≤ Real.log (u.factorial * (F.card:ℝ)) at logs
  rw [Real.log_mul hα.ne' hprod.ne', Real.log_prod (fun j hj => (bp j (Finset.mem_range.mp hj)).ne'),
    Real.log_mul (by positivity) hf.ne'] at logs
  have eq (j : ℕ) (hj : j ∈ Finset.range u) : Real.log (b j) =
      Real.log A + Real.log ((N-j:ℕ):ℝ) + k * Real.log (((N-j:ℕ):ℝ)/N) := by
    have hj' := hp j (Finset.mem_range.mp hj)
    dsimp only [b]
    rw [Real.log_mul (mul_pos hA hj').ne' (pow_pos (div_pos hj' hNr) _).ne',
      Real.log_mul hA.ne' hj'.ne', Real.log_pow]
  rw [Finset.sum_congr rfl eq, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    falling_log N u hu, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at logs
  have hfac : u.factorial ≤ N.descFactorial u := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.le_mul_of_pos_right _ (Nat.choose_pos hu)
  have lower := mul_le_mul_of_nonneg_left (depletion_sum hN hu) (Nat.cast_nonneg (α := ℝ) k)
  have lelog := Real.log_le_log (Nat.cast_pos.mpr u.factorial_pos) (Nat.cast_le.mpr hfac)
  change _ ≤ Real.log F.card
  linarith only [logs,lower,lelog]

end DesignThresholds.Shared.Greedy
