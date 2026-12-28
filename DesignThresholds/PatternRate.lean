module

public import DesignThresholds.PatternConcentration
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! Uniform finite deviation rate in the unrooted two-test estimate of Lemma 9. -/
noncomputable section
namespace DesignThresholds.Pattern
open Filter

/-- The tolerance is `n^(m-1/4)`. One exponential tilt pays both the individual
assignment fluctuation and the union over `exp(B*n^(r-1))` tests. Both cutoffs
depend only on the coordinate-load constant `A` and the test-count constant `B`. -/
theorem unrooted_rate {A B : ℝ} (hA : 0 < A) (_hB : 0 ≤ B) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m r : ℕ, 1 ≤ r → r ≤ m →
    ∃ t : ℝ, 0 ≤ t ∧ t * (A*(n : ℝ)^(m-r)) ≤ 1 ∧
    ∀ (q : ℕ) (T : ℝ), q ≤ n^r → T ≤ Real.exp (B*(n : ℝ)^(r-1)) →
      T * (2*Real.exp (q*(t*(A*(n : ℝ)^(m-r)))^2 - t*(n : ℝ)^((m : ℝ)-1/4))) ≤
        Real.exp (-c*(n : ℝ)^((r : ℝ)-1/2)) := by
  let k := 1/(2*(A+1)^2)
  have hk : 0 < k := by dsimp [k]; positivity
  have kA : k*A ≤ 1 := by
    dsimp [k]; rw [one_div, ← div_eq_inv_mul, div_le_one (by positivity)]
    nlinarith [sq_nonneg A]
  have kA' : k*A^2 ≤ 1/2 := by
    dsimp [k]; rw [one_div, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨M, hM⟩ := eventually_atTop.mp (((tendsto_rpow_atTop (show (0 : ℝ) < 1/2 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (4*(B+Real.log 2)/k))
  refine ⟨k/4,by positivity,max 1 M,?_⟩
  intro n hn m r hr hrm
  let x := (n : ℝ)
  have h1 : 1 ≤ x := by dsimp [x]; exact_mod_cast (by omega : 1 ≤ n)
  have hx : 0 < x := zero_lt_one.trans_le h1
  have hhalf : 4*(B+Real.log 2) ≤ x^(1/2 : ℝ)*k := (div_le_iff₀ hk).mp (hM n (by omega))
  let y := x^((r : ℝ)-1/2)
  let t := k*x^((r : ℝ)-m-1/4)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have eval (a b f : ℝ) (h : a+b=f) : x^a * x^b = x^f := by rw [← Real.rpow_add hx, h]
  have step : t*(A*x^(m-r)) = k*A*x^(-(1/4) : ℝ) := by
    dsimp [t]; rw [← Real.rpow_natCast, Nat.cast_sub hrm]
    calc
      _ = k*A*(x^((r : ℝ)-m-1/4)*x^((m : ℝ)-r)) := by ring
      _ = _ := by rw [eval _ _ (-(1/4)) (by ring)]
  have tilt : t*(A*x^(m-r)) ≤ 1 := by
    rw [step]; apply le_trans _ kA
    apply mul_le_of_le_one_right (mul_nonneg hk.le hA.le)
    exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  have power : x^r*(t*(A*x^(m-r)))^2 = k^2*A^2*y := by
    rw [step, mul_pow, ← Real.rpow_mul_natCast hx.le, ← Real.rpow_natCast x r]
    dsimp [y]
    calc
      _ = k^2*A^2*(x^(r : ℝ)*x^((-(1/4) : ℝ)*2)) := by ring
      _ = _ := by rw [eval _ _ ((r:ℝ)-1/2) (by ring)]
  have dev : t*x^((m : ℝ)-1/4) = k*y := by
    dsimp [t,y]; rw [mul_assoc, eval _ _ ((r:ℝ)-1/2) (by ring)]
  have ylarge : x^(r-1)*x^(1/2 : ℝ) = y := by
    rw [← Real.rpow_natCast x (r-1), Nat.cast_sub hr, Nat.cast_one]
    exact eval _ _ _ (by ring)
  refine ⟨t,ht,tilt,?_⟩
  intro q T hq hT
  change T * (2*Real.exp (_ - t*x^((m : ℝ)-1/4))) ≤ Real.exp (-(k/4)*y)
  have hqr : (q : ℝ) ≤ x^r := by dsimp [x]; exact_mod_cast hq
  have quad := mul_le_mul_of_nonneg_right hqr (sq_nonneg (t*(A*x^(m-r))))
  rw [power] at quad
  have ypos : 0 ≤ y := by dsimp [y]; positivity
  have variance := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left kA' hk.le) ypos
  have paid := mul_le_mul_of_nonneg_left hhalf (pow_nonneg hx.le (r-1))
  rw [← mul_assoc (x^(r-1)) (x^(1/2 : ℝ)) k, ylarge] at paid
  have logcost := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := r-1) h1) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  apply (mul_le_mul_of_nonneg_right hT (show 0 ≤ 2*Real.exp _ by positivity)).trans
  rw [← Real.exp_log (show (0 : ℝ) < 2 by norm_num), ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, dev]
  linarith only [quad, variance, paid, logcost]

/-- Unrooted Lemma 9 after supplying the deterministic load, coordinate count and
test-count estimates. The resulting bound is uniform in `p`, the assignment pool,
the tests and their common number of required faces. -/
theorem unrooted_simultaneous {A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ m r : ℕ, 1 ≤ r → r ≤ m →
    ∀ {E X T : Type*} [DecidableEq E] (Q : Finset E) (assign : Finset X) (req : X → Finset E)
      (tests : Finset T) (tested : T → Finset X) (l : ℕ) (p : ℝ), 0 ≤ p → p ≤ 1 →
      (∀ i ∈ tests, tested i ⊆ assign) → (∀ a ∈ assign, req a ⊆ Q) → (∀ a ∈ assign, (req a).card = l) →
      Q.card ≤ n^r → Real.log tests.card ≤ B*(n : ℝ)^(r-1) →
      (∀ e ∈ Q, ((assign.filter (e ∈ req ·)).card : ℝ) ≤ A*(n : ℝ)^(m-r)) →
      Bernoulli.prob Q p (fun H => ∃ i ∈ tests, (n : ℝ)^((m : ℝ)-1/4) ≤
        |(count (tested i) req H : ℝ)-p^l*(tested i).card|) ≤ Real.exp (-c*(n : ℝ)^((r : ℝ)-1/2)) := by
  obtain ⟨c,hc,N₀,bound⟩ := unrooted_rate hA hB
  refine ⟨c,hc,N₀,?_⟩
  intro n hn m r hr hm E X T _ Q assign req tests tested l p hp hp' sub inside size hQ testCount load
  obtain ⟨t,ht,hsmall,tail⟩ := bound n hn m r hr hm
  have hT : (tests.card : ℝ) ≤ Real.exp (B*(n : ℝ)^(r-1)) := by
    by_cases h : tests.Nonempty
    · exact (Real.log_le_iff_le_exp (Nat.cast_pos.mpr h.card_pos)).mp testCount
    · simp [Finset.not_nonempty_iff_eq_empty.mp h, (Real.exp_pos _).le]
  have h := simultaneous (z := (n : ℝ)^((m : ℝ)-1/4)) Q assign req tests tested (fun _ => A*(n : ℝ)^(m-r)) hp hp' ht
    sub inside size load (fun _ _ => hsmall)
  simp only [Finset.sum_const, nsmul_eq_mul] at h
  exact h.trans (tail Q.card tests.card hQ hT)

end DesignThresholds.Pattern
