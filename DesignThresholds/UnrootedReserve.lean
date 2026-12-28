module

public import DesignThresholds.PatternRate
public import DesignThresholds.PatternEstimates

@[expose] public section

/-! Unrooted reserve discrepancy with arbitrary tests on two sets of fewer
than r positions, as in Lemma 9. -/
noncomputable section
namespace DesignThresholds.Pattern

/-- For any fixed labelled rank-r pattern and deterministic candidate pool,
one Bernoulli reserve works for every pair of positions and membership tests.
The constants depend only on the numbers of positions and labels per face. -/
theorem unrooted_reserve (m r : ℕ) (hr : 1 ≤ r) (hrm : r ≤ m) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ,
    ∀ {P V : Type*} [Fintype P] [Fintype V] [DecidableEq P] [DecidableEq V],
    Fintype.card P = m → N₀ ≤ Fintype.card V →
    ∀ (Q : Finset (Finset V)) (A : Finset (P → V)) (pattern : Finset (Finset P)),
    (∀ R ∈ pattern, R.card = r) → (∀ e ∈ Q, e.card = r) →
    (∀ f ∈ A, Function.Injective f) → (∀ f ∈ A, requirements pattern f ⊆ Q) →
    ∀ (p : ℝ), 0 ≤ p → p ≤ 1 →
    let n : ℝ := Fintype.card V
    Bernoulli.prob Q p (fun H => ∃ S : Finset P, S.card < r ∧
      ∃ T : Finset P, T.card < r ∧ twoTestFailure A pattern S T p (n^((m : ℝ)-1/4)) H) ≤
        Real.exp (-c*n^((r : ℝ)-1/2)) := by
  classical
  let L : ℝ := ((2^m*r^r : ℕ) : ℝ)
  let B : ℝ := (2*m+2)*Real.log 2
  have hL : 0 < L := by dsimp [L]; exact_mod_cast Nat.mul_pos (by positivity) (pow_pos hr r)
  have logpos := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨c,hc,N,estimate⟩ := unrooted_simultaneous hL hB
  refine ⟨c,hc,max 1 N,?_⟩
  intro P V _ _ _ _ hP hN Q A pattern shape rank inj inside p hp hp'
  let n := Fintype.card V
  have hn : 1 ≤ n := (le_max_left _ _).trans hN
  let pairs := (Finset.univ : Finset (Finset P × Finset P)).filter
    (fun st => st.1.card < r ∧ st.2.card < r)
  let choices (st : Finset P × Finset P) := Finset (st.1 → V) × Finset (st.2 → V)
  let tests := pairs.sigma (fun st => (Finset.univ : Finset (choices st)))
  let tested (i : Sigma choices) := A.filter (fun f =>
    (fun a : i.1.1 => f a) ∈ i.2.1 ∧ (fun a : i.1.2 => f a) ∈ i.2.2)
  have test_fiber (st) (hst : st ∈ pairs) :
      (Finset.univ : Finset (choices st)).card ≤ 2^(2*n^(r-1)) := by
    obtain ⟨hS,hT⟩ := (Finset.mem_filter.mp hst).2
    change Fintype.card (Finset (st.1 → V) × Finset (st.2 → V)) ≤ _
    rw [test_pairs]
    apply Nat.pow_le_pow_right (by decide)
    have hs := Nat.pow_le_pow_right hn (by omega : st.1.card ≤ r-1)
    have ht := Nat.pow_le_pow_right hn (by omega : st.2.card ≤ r-1)
    change n^st.1.card + n^st.2.card ≤ _
    omega
  have hpairs : pairs.card ≤ 2^m*2^m := by
    apply (Finset.card_le_univ _).trans_eq
    simp [Fintype.card_finset,hP]
  have totals : tests.card ≤ 2^(2*m+2*n^(r-1)) := calc
    _ = ∑ st ∈ pairs, (Finset.univ : Finset (choices st)).card := Finset.card_sigma ..
    _ ≤ pairs.card*(2^(2*n^(r-1))) := pairs.sum_le_card_nsmul _ _ test_fiber
    _ ≤ (2^m*2^m)*2^(2*n^(r-1)) := Nat.mul_le_mul_right _ hpairs
    _ = _ := by rw [show 2*m+2*n^(r-1) = (m+m)+2*n^(r-1) by omega,pow_add,pow_add]
  have hTlog : Real.log tests.card ≤ B*(n:ℝ)^(r-1) := by
    by_cases h : tests.Nonempty
    · have big : (tests.card : ℝ) ≤ (2:ℝ)^(2*m+2*n^(r-1)) := by exact_mod_cast totals
      have hh := Real.log_le_log (Nat.cast_pos.mpr h.card_pos) big
      rw [Real.log_pow] at hh
      push_cast at hh
      have hxn := one_le_pow₀ (n := r-1) (show (1:ℝ) ≤ n by exact_mod_cast hn)
      have cost := mul_le_mul_of_nonneg_left hxn (mul_nonneg (Nat.cast_nonneg m) logpos)
      dsimp [B]
      linarith only [hh,cost]
    · simp [Finset.not_nonempty_iff_eq_empty.mp h,mul_nonneg hB (pow_nonneg (Nat.cast_nonneg n) (r-1))]
  have hQ : Q.card ≤ n^r := by
    have sub : Q ⊆ (Finset.univ : Finset V).powersetCard r :=
      fun e he => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rank e he⟩
    exact (Finset.card_le_card sub).trans (by simpa [n] using Nat.choose_le_pow (Fintype.card V) r)
  have hpat : pattern.card ≤ 2^m := by simpa [Fintype.card_finset,hP] using Finset.card_le_univ pattern
  have load (e) (he : e ∈ Q) : ((A.filter (e ∈ requirements pattern ·)).card:ℝ) ≤ L*(n:ℝ)^(m-r) := by
    have hd := unrooted_load A pattern shape e (rank e he)
    rw [hP,← mul_assoc] at hd
    dsimp [L,n]
    exact_mod_cast hd.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hpat))
  have h := estimate n ((le_max_right _ _).trans hN) m r hr hrm Q A (requirements pattern)
    tests tested pattern.card p hp hp' (fun _ _ => Finset.filter_subset ..) inside
    (fun f hf => card_requirements pattern f (inj f hf)) hQ hTlog load
  convert h using 1
  congr 1
  funext H
  apply propext
  constructor
  · rintro ⟨S,hS,T,hT,X,Y,hbad⟩
    exact ⟨⟨(S,T),(X,Y)⟩,Finset.mem_sigma.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hS,hT⟩,Finset.mem_univ _⟩,hbad⟩
  · rintro ⟨⟨⟨S,T⟩,⟨X,Y⟩⟩,hi,hbad⟩
    obtain ⟨hS,hT⟩ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hi).1).2
    exact ⟨S,hS,T,hT,X,Y,hbad⟩

end DesignThresholds.Pattern
