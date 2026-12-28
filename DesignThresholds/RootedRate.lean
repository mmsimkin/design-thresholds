module

public import DesignThresholds.PatternEstimates
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! Exponential tails and simultaneous polynomially many choices of root in Lemma 9. -/
noncomputable section
namespace DesignThresholds.Pattern

/-- A fixed relative tolerance gives exponentially small failure. The constant
precedes the ambient size; M n^(u−1) bounds one face load and L bounds the
number of required faces per assignment. -/
theorem rooted_rate {M L ε : ℝ} (hM : 0 < M) (hL : 0 < L) (hε : 0 < ε) :
    ∃ c > (0:ℝ), ∀ (n u : ℕ), 0 < n → 0 < u →
      ∃ t ≥ (0:ℝ), t*(M*(n:ℝ)^(u-1)) ≤ 1 ∧
        t^2 * (M*(n:ℝ)^(u-1)) * ((n:ℝ)^u*L) - t*(ε*(n:ℝ)^u) ≤ -c*n := by
  let k := min (1/M) (ε/(2*M*L))
  have hk : 0 < k := lt_min (by positivity) (by positivity)
  refine ⟨k*ε/2,by positivity,?_⟩
  intro n u hn hu
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  let H := (n:ℝ)^(u-1)
  have hH : 0 < H := pow_pos hn' _
  have hpow : (n:ℝ)^u = H*n := by
    dsimp [H]
    rw [← pow_succ, Nat.sub_add_cancel hu]
  have km := (le_div_iff₀ hM).mp (min_le_left _ _ : k ≤ 1/M)
  have kml := (le_div_iff₀ (by positivity : 0 < 2*M*L)).mp (min_le_right _ _ : k ≤ ε/(2*M*L))
  refine ⟨k/H,(div_pos hk hH).le,?_,?_⟩
  · change k/H*(M*H) ≤ 1
    rw [show k/H*(M*H) = k*M by field_simp]
    exact km
  · rw [hpow]
    change (k/H)^2*(M*H)*(H*n*L) - k/H*(ε*(H*n)) ≤ _
    have eq : (k/H)^2*(M*H)*(H*n*L) - k/H*(ε*(H*n)) = (k^2*M*L-k*ε)*n := by
      field_simp
    rw [eq]
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right kml hk.le) hn'.le]

open Filter Topology in
/-- A polynomial number of fixed-root failures is negligible at exponential rate. -/
theorem polynomial_root_tail (r : ℕ) (A : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => A*(n:ℝ)^r * Real.exp (-c*n)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (r:ℝ) c hc).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa [Function.comp_def, Real.rpow_natCast, mul_assoc] using h.const_mul A


/-- Fixed-root concentration with the constant chosen before the root, alphabet,
ambient types, eligible assignment family, sample rate and size n. -/
theorem uniform_rooted_count (u l r q : ℕ) (hu : 0 < u) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > (0:ℝ), ∀ {P V I : Type*} [DecidableEq P] [DecidableEq V] [Fintype P] [Fintype V]
      (n : ℕ) (Q : Finset (Finset V)) (A : Finset (P → V)) (idx : Finset I)
      (fixed : I → Finset V) (free : I → Finset P) (p : ℝ),
      0 < n → Fintype.card P = u → idx.card = l → Fintype.card V ≤ q*n →
      A.card ≤ n^u → (∀ i ∈ idx, (free i).Nonempty) → (∀ e ∈ Q, e.card = r) →
      (∀ f ∈ A, rootedRequirements idx fixed free f ⊆ Q) →
      (∀ f ∈ A, (rootedRequirements idx fixed free f).card = l) → 0 ≤ p → p ≤ 1 →
      Bernoulli.prob Q p (fun H => ε*(n:ℝ)^u ≤
        |(count A (rootedRequirements idx fixed free) H:ℝ) - p^l*A.card|) ≤
          2*Real.exp (-c*n) := by
  let M := max 1 (l*(r*q^(u-1)))
  let L := max 1 l
  obtain ⟨c,hc,rate⟩ := rooted_rate (M := (M:ℝ)) (L := (L:ℝ))
    (Nat.cast_pos.mpr (show 1 ≤ M from le_max_left _ _))
    (Nat.cast_pos.mpr (show 1 ≤ L from le_max_left _ _)) hε
  refine ⟨c,hc,?_⟩
  intro P V I _ _ _ _ n Q A idx fixed free p hn uSize lSize vSize aSize freeEach rank inside distinct hp hp'
  let Δ := idx.card*(r*(Fintype.card V)^(Fintype.card P-1))
  have load : Δ ≤ M*n^(u-1) := calc
    _ ≤ l*(r*(q*n)^(u-1)) := by dsimp only [Δ]; rw [uSize,lSize]; gcongr
    _ = (l*(r*q^(u-1)))*n^(u-1) := by rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (le_max_right _ _)
  have ld : (Δ:ℝ) ≤ (M:ℝ)*(n:ℝ)^(u-1) := by exact_mod_cast load
  have total : ((A.card*idx.card:ℕ):ℝ) ≤ (n:ℝ)^u*(L:ℝ) := by
    exact_mod_cast Nat.mul_le_mul aSize (lSize.le.trans (le_max_right _ _))
  obtain ⟨t, ht, small, tail⟩ := rate n u hn hu
  have bound := rooted_estimate Q A idx fixed free freeEach rank inside
    (fun f hf => (distinct f hf).trans lSize.symm) hp hp' ht
    ((mul_le_mul_of_nonneg_left ld ht).trans small) (z := ε*(n:ℝ)^u)
  rw [lSize] at bound
  apply bound.trans
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_trans _ tail)) (by norm_num)
  apply sub_le_sub_right
  rw [← lSize]
  exact mul_le_mul (mul_le_mul_of_nonneg_left ld (sq_nonneg t)) total
    (Nat.cast_nonneg _) (by positivity)

/-- A polynomial number of tests can use the same physical sample. No independence
between their bad events is required. -/
theorem simultaneous_rooted_bound {V T : Type*} [DecidableEq V] (Q : Finset (Finset V))
    (tests : Finset T) (bad : T → Finset (Finset V) → Prop) {n m : ℕ} {K c p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (how_many : (tests.card:ℝ) ≤ K*(n:ℝ)^m)
    (single : ∀ t ∈ tests, Bernoulli.prob Q p (bad t) ≤ 2*Real.exp (-c*n)) :
    Bernoulli.prob Q p (fun H => ∃ t ∈ tests, bad t H) ≤
      (2*K)*(n:ℝ)^m*Real.exp (-c*n) := by
  apply (Bernoulli.prob_exists_le_sum Q hp hp' tests bad).trans
  apply (Finset.sum_le_sum single).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  calc
    _ ≤ (K*(n:ℝ)^m)*(2*Real.exp (-c*n)) :=
      mul_le_mul_of_nonneg_right how_many (by positivity)
    _ = _ := by ring

/-- Replace the exact pool mean by p^l n^u. A placement defect of b n^(u−1)
costs at most half of the prescribed tolerance once ε n ≥ 2b. -/
theorem rooted_normalize_deviation {n u l a b : ℕ} (hu : 0 < u)
    (size : a ≤ n^u) (defect : n^u ≤ a+b*n^(u-1)) {p ε X : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (large : 2*(b:ℝ) ≤ ε*n)
    (bad : ε*(n:ℝ)^u ≤ |X-p^l*(n:ℝ)^u|) :
    ε/2*(n:ℝ)^u ≤ |X-p^l*(a:ℝ)| := by
  have below : (a:ℝ) ≤ (n:ℝ)^u := by exact_mod_cast size
  have upper : (n:ℝ)^u ≤ a+(b:ℝ)*(n:ℝ)^(u-1) := by exact_mod_cast defect
  have scale := mul_le_mul_of_nonneg_right large (show 0 ≤ (n:ℝ)^(u-1) by positivity)
  have powEq : (n:ℝ)^(u-1)*n = (n:ℝ)^u := by rw [← pow_succ, Nat.sub_add_cancel hu]
  have center : |p^l*(a:ℝ) - p^l*(n:ℝ)^u| ≤ (n:ℝ)^u-a := by
    rw [abs_sub_comm, ← mul_sub, abs_of_nonneg (mul_nonneg (pow_nonneg hp _) (sub_nonneg.mpr below))]
    exact mul_le_of_le_one_left (sub_nonneg.mpr below) (pow_le_one₀ hp hp')
  have tri := abs_sub_le X (p^l*(a:ℝ)) (p^l*(n:ℝ)^u)
  have room : (b:ℝ)*(n:ℝ)^(u-1) ≤ ε/2*(n:ℝ)^u := by
    rw [← powEq]
    linarith only [scale]
  linarith only [tri, bad, center, upper,room]

end DesignThresholds.Pattern
