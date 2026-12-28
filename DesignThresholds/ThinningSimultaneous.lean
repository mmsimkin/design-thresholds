module

public import DesignThresholds.ThinningLoads
public import DesignThresholds.VariableConcentration
public import DesignThresholds.RootedRate

@[expose] public section

/-! Simultaneous concentration of central counts and reserve projections. -/
noncomputable section
namespace DesignThresholds.ReserveThinning
open Filter

/-- Each test on a projection has at most n coordinates of unit oscillation.
The tilt gives inverse-polynomial failure at the scale sqrt(n log n). -/
private theorem projection_tilt (k n : ℕ) (hn : 1 ≤ n) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      Real.exp (t^2*n - t*((k+2:ℝ)*Real.sqrt (n*Real.log n))) ≤ 1/(n:ℝ)^(k+1) := by
  let x := (n:ℝ)
  have one : 1 ≤ x := by dsimp [x]; exact_mod_cast hn
  have pos : 0 < x := zero_lt_one.trans_le one
  have logpos := Real.log_nonneg one
  let a := Real.sqrt (x*Real.log x)
  have sq : a^2 = x*Real.log x := Real.sq_sqrt (mul_nonneg pos.le logpos)
  have apos : 0 ≤ a := Real.sqrt_nonneg _
  have ax : a ≤ x := by
    have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos pos) pos.le
    nlinarith
  refine ⟨a/x,div_nonneg apos pos.le,(div_le_one pos).mpr ax,?_⟩
  change Real.exp ((a/x)^2*x - a/x*((k+2:ℝ)*a)) ≤ 1/x^(k+1)
  have eq : (a/x)^2*x - a/x*((k+2:ℝ)*a) = -((k+1:ℕ):ℝ)*Real.log x := by
    push_cast
    field_simp
    nlinarith only [sq,congrArg ((k:ℝ)*·) sq]
  rw [eq,neg_mul,Real.exp_neg,← Real.log_pow,Real.exp_log (pow_pos pos _),one_div]

/-- For a polynomial number of root statistics and projection slices, one
subsample meets all tolerances. A and k bound both family sizes. L bounds the
sum of loads of a root after normalization by n^s. -/
theorem simultaneous_statistics (k A L s : ℕ) (hL : 0 < L) (hs : 0 < s) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ {E R : Type*} [DecidableEq E]
    (X : Finset E) (w : E → ℝ) (roots : Finset R) (slices : Finset (Finset E))
    (stat : R → Finset E → ℝ) (c : R → E → ℕ),
    (∀ f ∈ X, 0 ≤ w f) → (∀ f ∈ X, w f ≤ 1) →
    roots.card ≤ A*n^k → slices.card ≤ A*n^k →
    (∀ i ∈ roots, ∀ f ∈ X, ∀ Y ⊆ X, |stat i (insert f Y)-stat i Y| ≤ c i f) →
    (∀ i ∈ roots, ∀ f ∈ X, c i f ≤ n^(s-1)) → (∀ i ∈ roots, ∑ f ∈ X, c i f ≤ n^s*L) →
    (∀ j ∈ slices, (X.filter (fun f => f ∈ j)).card ≤ n) →
    ∃ Y ⊆ X,
      (∀ i ∈ roots, |stat i Y-VariableBernoulli.expect X w (stat i)| < ε*(n:ℝ)^s) ∧
      (∀ j ∈ slices, |intersectionCount j Y-VariableBernoulli.expect X w (intersectionCount j)| <
        (k+2:ℝ)*Real.sqrt (n*Real.log n)) := by
  classical
  obtain ⟨b,hb,rate⟩ := Pattern.rooted_rate (M := 1) (L := (L:ℝ)) (by norm_num) (by exact_mod_cast hL) hε
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((Pattern.polynomial_root_tail k (2*A) hb).eventually_lt_const
    (show (0:ℝ) < 1/2 by norm_num))
  refine ⟨max M (4*A+1),?_⟩
  intro n hn E R _ X w roots slices stat c lo hi rcount scount osc peak total sliceSize
  have hn1 : 1 ≤ n := by omega
  have hpos : 0 < (n:ℝ) := by exact_mod_cast hn1
  obtain ⟨t, ht, tsmall, ttail⟩ := rate n s hn1 hs
  simp only [one_mul] at tsmall ttail
  obtain ⟨u,hu,usmall,utail⟩ := projection_tilt k n hn1
  let rootZ := ε*(n:ℝ)^s
  let sliceZ := (k+2:ℝ)*Real.sqrt (n*Real.log n)
  let d (j : Finset E) (f : E) := if f ∈ j then (1:ℝ) else 0
  let tests := roots.disjSum slices
  let Z := Sum.elim (fun _ : R => rootZ) (fun _ : Finset E => sliceZ)
  let tilt := Sum.elim (fun _ : R => t) (fun _ : Finset E => u)
  let env := Sum.elim (fun i f => (c i f:ℝ)) d
  let counts := Sum.elim stat intersectionCount
  have tpos (i) (_ : i ∈ tests) : 0 ≤ tilt i := by cases i <;> assumption
  have bound (i) (hI : i ∈ tests) (f) (hf : f ∈ X) (Y) (sub : Y ⊆ X) :
      |counts i (insert f Y)-counts i Y| ≤ env i f := by
    cases i with
    | inl i => exact osc i (Finset.inl_mem_disjSum.mp hI) f hf Y sub
    | inr j => exact intersection_oscillation j Y f
  have small (i) (hI : i ∈ tests) (f) (hf : f ∈ X) : tilt i * env i f ≤ 1 := by
    cases i with
    | inl i =>
      apply le_trans _ tsmall
      apply mul_le_mul_of_nonneg_left _ ht
      change (c i f:ℝ) ≤ (n:ℝ)^(s-1)
      exact_mod_cast peak i (Finset.inl_mem_disjSum.mp hI) f hf
    | inr j =>
      change u*d j f ≤ 1
      by_cases h : f ∈ j <;> simp [d,h,usmall]
  let cost (i : R ⊕ Finset E) := 2*Real.exp ((∑ f ∈ X, (tilt i*env i f)^2)-tilt i*Z i)
  have rootCost (i) (hI : i ∈ roots) : cost (.inl i) ≤ 2*Real.exp (-b*n) := by
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_trans _ ttail)) (by norm_num)
    apply sub_le_sub_right
    have tot : (∑ f ∈ X, (c i f:ℝ)) ≤ (n:ℝ)^s*L := by exact_mod_cast total i hI
    calc
      _ ≤ ∑ f ∈ X, (t^2*(n:ℝ)^(s-1))*(c i f:ℝ) := by
        apply Finset.sum_le_sum
        intro f hf
        have h : (c i f:ℝ) ≤ (n:ℝ)^(s-1) := by exact_mod_cast peak i hI f hf
        change (t*(c i f:ℝ))^2 ≤ _
        nlinarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ t^2*(c i f:ℝ) by positivity)]
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left tot (by positivity)
  have sliceCost (j) (hj : j ∈ slices) : cost (.inr j) ≤ 2*(1/(n:ℝ)^(k+1)) := by
    apply mul_le_mul_of_nonneg_left (le_trans (Real.exp_le_exp.mpr _) utail) (by norm_num)
    apply sub_le_sub_right
    have h : ((X.filter (fun f => f ∈ j)).card:ℝ) ≤ n := by exact_mod_cast sliceSize j hj
    calc
      _ = ∑ f ∈ X, if f ∈ j then u^2 else 0 := by
        apply Finset.sum_congr rfl
        intro f _
        by_cases h : f ∈ j <;> simp [d,tilt,env,h]
      _ = u^2*(X.filter (fun f => f ∈ j)).card := by simp [Finset.filter_mem_eq_inter,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg _)
  have budget : ∑ i ∈ tests, cost i < 1 := by
    rw [Finset.sum_disjSum]
    have hR : (∑ i ∈ roots, cost (.inl i)) ≤ roots.card * (2*Real.exp (-b*n)) := by simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum rootCost
    have hS : (∑ j ∈ slices, cost (.inr j)) ≤ slices.card*(2*(1/(n:ℝ)^(k+1))) := by simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum sliceCost
    have hRc : (roots.card:ℝ) ≤ A*(n:ℝ)^k := by exact_mod_cast rcount
    have hSc : (slices.card:ℝ) ≤ A*(n:ℝ)^k := by exact_mod_cast scount
    have rr := (hR.trans (mul_le_mul_of_nonneg_right hRc (by positivity)))
    have ss := (hS.trans (mul_le_mul_of_nonneg_right hSc (by positivity)))
    have hExp := hM n (by omega)
    have frac : (A:ℝ)*(n:ℝ)^k*(2*(1/(n:ℝ)^(k+1))) = (2*A)/n := by
      rw [pow_succ]; field_simp
    rw [frac] at ss
    have a : 4*(A:ℝ) < n := by exact_mod_cast (by omega : 4*A < n)
    have hh : (2*A:ℝ)/n < 1/2 := (div_lt_iff₀ hpos).mpr (by linarith)
    linarith only [rr,ss,hh,hExp]
  obtain ⟨Y,sub,good⟩ := VariableBernoulli.exists_simultaneous X lo hi tests counts env tilt Z
    tpos bound small budget
  exact ⟨Y,sub,fun i h => good (.inl i) (Finset.inl_mem_disjSum.mpr h),
    fun j h => good (.inr j) (Finset.inr_mem_disjSum.mpr h)⟩

end DesignThresholds.ReserveThinning
