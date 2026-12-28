module

public import DesignThresholds.Expectation

@[expose] public section

/-! Finite weighted hit estimates for the random restriction in §5. The groups may
overlap arbitrarily. The bounds apply to fixed group data, in particular after an
earlier history whenever the symbols at this slot are still fresh Bernoulli bits. -/

noncomputable section
namespace DesignThresholds.Shared.Restriction

open Bernoulli

variable {E I : Type*} [DecidableEq E]

def miss (A H : Finset E) : ℝ := if Disjoint H A then 1 else 0

/-- The weight contributed by the groups that contain at least one sampled symbol. -/
def hitWeight (G : Finset I) (A : I → Finset E) (w : I → ℝ) (H : Finset E) : ℝ :=
  ∑ i ∈ G, w i * (1 - miss (A i) H)

theorem hitWeight_eq (G : Finset I) (A : I → Finset E) (w : I → ℝ) (H : Finset E) :
    hitWeight G A w H = ∑ i ∈ G, if Disjoint H (A i) then 0 else w i := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : Disjoint H (A i) <;> simp [miss, h]

private theorem expect_miss {Q A : Finset E} (p : ℝ) (ha : A ⊆ Q) :
    expect Q p (miss A) = (1 - p) ^ A.card := by
  unfold miss
  rw [expect_indicator, prob_avoid p ha]

theorem expect_hitWeight {Q : Finset E} (p : ℝ) (G : Finset I) (A : I → Finset E)
    (w : I → ℝ) (ha : ∀ i ∈ G, A i ⊆ Q) :
    expect Q p (hitWeight G A w) = ∑ i ∈ G, w i * (1 - (1 - p) ^ (A i).card) := by
  unfold hitWeight
  rw [expect_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [expect_const_mul, expect_sub, expect_const, expect_miss p (ha i hi)]

private theorem centered_product {Q A B : Finset E} (p : ℝ) (ha : A ⊆ Q) (hb : B ⊆ Q) :
    expect Q p (fun H => ((1-p)^A.card - miss A H) * ((1-p)^B.card - miss B H)) =
      (1-p)^(A ∪ B).card - (1-p)^A.card * (1-p)^B.card := by
  let a := (1-p)^A.card
  let b := (1-p)^B.card
  have both (H : Finset E) : miss (A ∪ B) H = miss A H * miss B H := by
    by_cases ha : Disjoint H A <;> simp [miss, ha]
  have term (H : Finset E) : (a - miss A H) * (b - miss B H) =
      (miss (A ∪ B) H - a * miss B H) - (b * miss A H - a * b) := by rw [both]; ring
  change expect Q p (fun H => (a - miss A H) * (b - miss B H)) = _
  simp_rw [term]
  rw [expect_sub, expect_sub, expect_sub, expect_const_mul, expect_const_mul,
    expect_const, expect_miss p (Finset.union_subset ha hb), expect_miss p hb, expect_miss p ha]
  dsimp [a, b]
  ring

private theorem hit_upper {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (n : ℕ) :
    1 - (1-p)^n ≤ p * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hb : 1-p ≤ 1 := by linarith
    have h := mul_le_mul_of_nonneg_left (pow_le_one₀ (sub_nonneg.mpr hp') hb (n := n)) hp
    rw [pow_succ, Nat.cast_succ]
    linarith only [ih, h, show (1-p)^n * (1-p) = (1-p)^n - p * (1-p)^n by ring,
      show p * ((n : ℝ) + 1) = p * n + p by ring]

private theorem covariance_bound {Q A B : Finset E} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ha : A ⊆ Q) (hb : B ⊆ Q) :
    expect Q p (fun H => ((1-p)^A.card - miss A H) * ((1-p)^B.card - miss B H)) ≤
      p * (A ∩ B).card := by
  rw [centered_product p ha hb, ← pow_add, ← Finset.card_union_add_card_inter, pow_add, ← mul_one_sub]
  have hbnd : 1-p ≤ 1 := by linarith
  refine (mul_le_of_le_one_left ?_ (pow_le_one₀ (sub_nonneg.mpr hp') hbnd)).trans
    (hit_upper hp hp' _)
  exact sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp') hbnd)

/-- Total weight of the groups containing x. -/
def load (G : Finset I) (A : I → Finset E) (w : I → ℝ) (x : E) : ℝ :=
  ∑ i ∈ G, if x ∈ A i then w i else 0

private theorem overlaps {Q : Finset E} (G : Finset I) (A : I → Finset E) (w : I → ℝ)
    (ha : ∀ i ∈ G, A i ⊆ Q) :
    ∑ i ∈ G, ∑ j ∈ G, w i * w j * (↑(A i ∩ A j).card : ℝ) =
      ∑ x ∈ Q, (load G A w x)^2 := by
  classical
  have pair (i j : I) (hi : i ∈ G) :
      w i * w j * (↑(A i ∩ A j).card : ℝ) =
        ∑ x ∈ Q, (if x ∈ A i then w i else 0) * (if x ∈ A j then w j else 0) := by
    have eq : Q.filter (fun x => x ∈ A i ∧ x ∈ A j) = A i ∩ A j := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_inter]
      exact ⟨And.right, fun h => ⟨ha i hi h.1, h⟩⟩
    have prod (x : E) : (if x ∈ A i then w i else 0) * (if x ∈ A j then w j else 0) =
        if x ∈ A i ∧ x ∈ A j then w i * w j else 0 := by
      split_ifs <;> simp_all
    simp_rw [prod]
    rw [← Finset.sum_filter, Finset.sum_const, eq, nsmul_eq_mul, mul_comm]
  calc
    _ = ∑ i ∈ G, ∑ j ∈ G, ∑ x ∈ Q,
          (if x ∈ A i then w i else 0) * (if x ∈ A j then w j else 0) := by
      exact Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j _ => pair i j hi))
    _ = _ := by
      simp only [load, sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm (s := Q)]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp only [mul_comm]

/-- Variance of the weighted sum of hit indicators, uniformly over the symbol sets
and nonnegative weights. -/
theorem variance_hitWeight {Q : Finset E} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (G : Finset I) (A : I → Finset E) (w : I → ℝ) (ha : ∀ i ∈ G, A i ⊆ Q)
    (hw : ∀ i ∈ G, 0 ≤ w i) :
    expect Q p (fun H => (hitWeight G A w H - expect Q p (hitWeight G A w))^2) ≤
      p * ∑ x ∈ Q, (load G A w x)^2 := by
  let dev (i : I) (H : Finset E) := (1-p)^(A i).card - miss (A i) H
  have center (H : Finset E) : hitWeight G A w H - expect Q p (hitWeight G A w) =
      ∑ i ∈ G, w i * dev i H := by
    rw [expect_hitWeight p G A w ha]
    unfold hitWeight
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by dsimp [dev]; ring)
  have expand (H : Finset E) : (hitWeight G A w H - expect Q p (hitWeight G A w))^2 =
      ∑ i ∈ G, ∑ j ∈ G, (w i * w j) * (dev i H * dev j H) := by
    rw [center, sq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  simp_rw [expand, expect_sum, expect_const_mul]
  rw [← overlaps G A w ha, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  calc
    _ ≤ (w i * w j) * (p * (A i ∩ A j).card) :=
      mul_le_mul_of_nonneg_left (covariance_bound hp hp' (ha i hi) (ha j hj))
        (mul_nonneg (hw i hi) (hw j hj))
    _ = _ := by ring

/-- Input mass before the restriction, one contribution for each displayed symbol. -/
def groupMass (G : Finset I) (A : I → Finset E) (w : I → ℝ) : ℝ :=
  ∑ i ∈ G, w i * (A i).card

theorem sum_load {Q : Finset E} (G : Finset I) (A : I → Finset E) (w : I → ℝ)
    (ha : ∀ i ∈ G, A i ⊆ Q) : ∑ x ∈ Q, load G A w x = groupMass G A w := by
  classical
  unfold load groupMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  have eq : Q.filter (fun x => x ∈ A i) = A i := by
    ext x
    exact Finset.mem_filter.trans ⟨And.right, fun h => ⟨ha i hi h, h⟩⟩
  rw [← Finset.sum_filter, Finset.sum_const, eq, nsmul_eq_mul, mul_comm]

private theorem hit_lower {p : ℝ} (hp' : p ≤ 1) (n : ℕ) :
    p * n ≤ (1 + p * n) * (1 - (1-p)^n) := by
  suffices h : (1+p*n) * (1-p)^n ≤ 1 by linarith only [h]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, pow_succ]
    have h := mul_nonneg (mul_nonneg (sq_nonneg p) (by positivity : 0 ≤ (n : ℝ) + 1))
      (pow_nonneg (sub_nonneg.mpr hp') n)
    linarith only [h, ih]

/-- For groups of size at most h/p, the input mass controls the expected star mass
before multiplication by the per-star weight. -/
theorem small_mean {Q : Finset E} {p h : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hh : 1 ≤ h)
    (G : Finset I) (A : I → Finset E) (w : I → ℝ) (ha : ∀ i ∈ G, A i ⊆ Q)
    (hw : ∀ i ∈ G, 0 ≤ w i) (small : ∀ i ∈ G, p * (A i).card ≤ h) :
    p * groupMass G A w ≤ 2 * h * expect Q p (hitWeight G A w) := by
  rw [expect_hitWeight p G A w ha, groupMass, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hl := hit_lower hp' (A i).card
  have hm := mul_le_mul_of_nonneg_right (show 1 + p * (A i).card ≤ 2*h by linarith [small i hi])
    (sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp') (show 1-p ≤ 1 by linarith) (n := (A i).card)))
  linarith only [mul_le_mul_of_nonneg_left (hl.trans hm) (hw i hi)]

/-- The paper's small-group failure estimate, with finite constant 16. Z is the
total input mass at the slot. Its small groups have mass between Z/h and Z, and
the load of each symbol is at most pZ/h⁸ at the nondeletion branch. -/
theorem small_failure {Q : Finset E} {p h Z : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hh : 1 ≤ h)
    (hz : 0 < Z) (G : Finset I) (A : I → Finset E) (w : I → ℝ)
    (ha : ∀ i ∈ G, A i ⊆ Q) (hw : ∀ i ∈ G, 0 ≤ w i)
    (small : ∀ i ∈ G, p * (A i).card ≤ h) (hlo : Z ≤ h * groupMass G A w)
    (hhi : groupMass G A w ≤ Z) (cap : ∀ x ∈ Q, h^8 * load G A w x ≤ p*Z) :
    prob Q p (fun H => 2 * hitWeight G A w H ≤ expect Q p (hitWeight G A w)) ≤ 16 / h^4 := by
  let Y := hitWeight G A w
  let m := expect Q p Y
  let bad := fun H => 2 * Y H ≤ m
  have hh0 : 0 < h := by linarith
  have mean : p*Z ≤ 2*h^2*m := by
    have h₁ := mul_le_mul_of_nonneg_left hlo hp.le
    have h₂ := mul_le_mul_of_nonneg_left (small_mean hp.le hp' hh G A w ha hw small) hh0.le
    change _ ≤ h * (2 * h * m) at h₂
    linarith only [h₁, h₂]
  have hm : 0 < m := by
    by_contra! hn
    exact (not_lt_of_ge mean) ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hn).trans_lt
      (mul_pos hp hz))
  have load_nonneg (x : E) : 0 ≤ load G A w x :=
    Finset.sum_nonneg fun i hi => by split_ifs <;> simp_all
  have load_sq : h^8 * (∑ x ∈ Q, (load G A w x)^2) ≤ p*Z^2 := by
    calc
      _ ≤ ∑ x ∈ Q, (p*Z) * load G A w x := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro x hx
        linarith only [mul_le_mul_of_nonneg_right (cap x hx) (load_nonneg x)]
      _ = (p*Z) * groupMass G A w := by rw [← Finset.mul_sum, sum_load G A w ha]
      _ ≤ p*Z^2 := by linarith only [mul_le_mul_of_nonneg_left hhi (mul_pos hp hz).le]
  have chev : (m/2)^2 * prob Q p bad ≤ expect Q p (fun H => (Y H - m)^2) := by
    apply event_bound Q hp.le hp' bad _ _ (fun H _ => sq_nonneg _)
    intro H _ hH
    have hh' : 2 * Y H ≤ m := hH
    have dl : m/2 ≤ m - Y H := by linarith
    linarith only [pow_le_pow_left₀ (by positivity) dl 2]
  have bound := chev.trans (variance_hitWeight hp.le hp' G A w ha hw)
  have b := mul_le_mul_of_nonneg_left bound (show 0 ≤ h^8 by positivity)
  have c := mul_le_mul_of_nonneg_left load_sq hp.le
  have d := pow_le_pow_left₀ (mul_pos hp hz).le mean 2
  change prob Q p bad ≤ 16 / h^4
  apply (le_div_iff₀ (by positivity : 0 < h^4)).mpr
  apply (le_of_mul_le_mul_left (a := h^4 * m^2) _ (by positivity))
  linarith only [b, c, d]

end DesignThresholds.Shared.Restriction
