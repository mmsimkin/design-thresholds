module

public import DesignThresholds.ReserveDiscrepancy

@[expose] public section

/-! Simultaneous rooted and two-test reserve counts on a single physical sample (§7, Lemma 9). -/
noncomputable section
namespace DesignThresholds.ReservePattern

open Filter Topology

/-- One of the two arbitrary membership tests on fewer than r named positions
detects a discrepancy at least N^(m−1/4), where N is the total vertex count. -/
def unrootedFailure {q : ℕ} (R : Finset (Fin q)) (r N : ℕ) {V : Type*} [DecidableEq V]
    (A : Finset (↥(domain R r) → V)) (p : ℝ) (H : Finset (Finset V)) : Prop :=
  let m := r + (q-r)*q.choose r
  ∃ S : Finset ↥(domain R r), S.card < r ∧
    ∃ T : Finset ↥(domain R r), T.card < r ∧
      Pattern.twoTestFailure A (testsShape R r) S T p ((N:ℝ)^((m:ℝ)-1/4)) H

/-- All the root embeddings and pairs of tests in this event see the same H. -/
def patternCountFailure (q r n N : ℕ) {V : Type*} [DecidableEq V]
    (alphabet : (R : Finset (Fin q)) → ↥(free R r) → Finset V)
    (allowed : (R : Finset (Fin q)) → (↥(fixed R) ↪ V) → Prop)
    (A : (R : Finset (Fin q)) → Finset (↥(domain R r) → V)) (p ε : ℝ) (H : Finset (Finset V)) : Prop :=
  anyRootFailure q r n alphabet allowed p ε H ∨ ∃ R ∈ ordinary q r, unrootedFailure R r N (A R) p H

private theorem joint_bound {X I : Type*} [DecidableEq X] (Q : Finset X) (types : Finset I)
    (a : Finset X → Prop) (b : I → Finset X → Prop) {p β : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (ha : Bernoulli.prob Q p a ≤ β)
    (hb : ∀ i ∈ types, Bernoulli.prob Q p (b i) ≤ β) :
    Bernoulli.prob Q p (fun H => a H ∨ ∃ i ∈ types, b i H) ≤ ((types.card:ℝ)+1)*β := by
  classical
  have h := Bernoulli.prob_exists_le_sum Q hp hp' types b
  have hu := h.trans (Finset.sum_le_sum hb)
  rw [Finset.sum_const,nsmul_eq_mul] at hu
  have pair : Bernoulli.prob Q p (fun H => a H ∨ ∃ i ∈ types, b i H) ≤
      Bernoulli.prob Q p a + Bernoulli.prob Q p (fun H => ∃ i ∈ types, b i H) := by
    rw [← Bernoulli.expect_indicator,← Bernoulli.expect_indicator,← Bernoulli.expect_indicator,
      ← Bernoulli.expect_add]
    apply Bernoulli.expect_mono Q hp hp'
    intro H _
    by_cases hA : a H <;> by_cases hB : ∃ i ∈ types, b i H <;> simp [hA,hB]
  linarith only [pair,ha,hu]

private theorem small_discrepancy {q r : ℕ} (hrq : r < q) (hr : 1 ≤ r) {β : ℝ} (hβ : 0 < β) :
    ∀ᶠ n : ℕ in atTop, ∀ R ∈ ordinary q r, ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      Bernoulli.prob (ordinary n r) p (unrootedFailure R r n (ordinaryPool R r n) p) ≤ β ∧
      Bernoulli.prob (partite q n r) p (unrootedFailure R r (q*n) (partitePool R r n) p) ≤ β := by
  apply (eventually_all_finset _).mpr
  intro R hR
  obtain ⟨c,hc,N₀,bound⟩ := unrooted_ordinary_partite R r (mem_ordinary.mp hR) hr hrq
  have hhalf : (0:ℝ) < (r:ℝ)-1/2 := by linarith only [show (1:ℝ) ≤ r by exact_mod_cast hr]
  have hpow := (tendsto_rpow_atTop hhalf).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have decay : Tendsto (fun n : ℕ => Real.exp (-c*(n:ℝ)^((r:ℝ)-1/2))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hpow.const_mul_atTop_of_neg (neg_neg_of_pos hc))
  filter_upwards [eventually_ge_atTop N₀,decay.eventually_lt_const hβ] with n hn hsmall
  intro p hp hp'
  obtain ⟨h1,h2⟩ := bound n hn p hp hp'
  refine ⟨h1.trans hsmall.le, h2.trans (le_trans ?_ hsmall.le)⟩
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hc.le)
  apply Real.rpow_le_rpow (Nat.cast_nonneg n) _ hhalf.le
  exact_mod_cast Nat.le_mul_of_pos_left n (Nat.zero_lt_of_lt hrq)

/-- Lemma 9. For either physical model, eventually the probability that *any*
of the two assertions fails is at most δ. The bound is uniform in p. The
rooted relative tolerance is ε, and the unrooted discrepancy scale uses the
total vertex count, n in the ordinary model and qn in the partite model. -/
theorem uniform_pattern_counts {q r : ℕ} (hrq : r < q) (hr : 1 ≤ r) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      Bernoulli.prob (ordinary n r) p (patternCountFailure q r n n
        (fun R => ordinaryAlphabet R r n) (fun _ _ => True) (fun R => ordinaryPool R r n) p ε) ≤ δ ∧
      Bernoulli.prob (partite q n r) p (patternCountFailure q r n (q*n)
        (fun R => partiteAlphabet R r n) (fun _ a => ∀ i, (a i).1 = i.val.1)
        (fun R => partitePool R r n) p ε) ≤ δ := by
  let β := δ / ((q.choose r:ℝ)+1)
  have hβ : 0 < β := div_pos hδ (by positivity)
  have spent : (((ordinary q r).card:ℝ)+1)*β = δ := by
    dsimp only [β]
    rw [card_ordinary]
    field_simp
  filter_upwards [rooted_reserves_eventually hrq hε hβ, small_discrepancy hrq hr hβ] with n roots tests
  intro p hp hp'
  obtain ⟨o,p'⟩ := roots p hp hp'
  exact ⟨(joint_bound _ _ _ _ hp hp' o (fun R hR => (tests R hR p hp hp').1)).trans_eq spent,
    (joint_bound _ _ _ _ hp hp' p' (fun R hR => (tests R hR p hp hp').2)).trans_eq spent⟩

end DesignThresholds.ReservePattern
