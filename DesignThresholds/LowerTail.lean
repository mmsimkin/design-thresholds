module

public import DesignThresholds.SecondMoment
public import DesignThresholds.LowerTailEstimates
public import DesignThresholds.PartiteStars
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

/-! The subcritical half of Theorem 1 in both settings, for arbitrary positive multiplicity. -/
namespace DesignThresholds

theorem ordinary_codegree_le {n q r : ℕ} {e f : Finset (Fin n)}
    (he : e ∈ ordinary n r) (hf : f ∈ ordinary n r) (hne : e ≠ f) (hrq : r < q) :
    (star (ordinary n q) (e ∪ f)).card ≤ n ^ (q-r-1) := by
  have hnsub : ¬ f ⊆ e := fun hs => hne (Finset.eq_of_subset_of_card_le hs
    (by rw [mem_ordinary.mp he, mem_ordinary.mp hf])).symm
  obtain ⟨v, hv, hve⟩ := Finset.not_subset.mp hnsub
  have hcard : (insert v e).card = r + 1 := by rw [Finset.card_insert_of_notMem hve, mem_ordinary.mp he]
  have hincl : insert v e ⊆ e ∪ f :=
    Finset.insert_subset (Finset.mem_union_right _ hv) Finset.subset_union_left
  have hsub : star (ordinary n q) (e ∪ f) ⊆ star (ordinary n q) (insert v e) := by
    intro t ht
    obtain ⟨ht, hcov⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨ht, hincl.trans hcov⟩
  calc
    _ ≤ (star (ordinary n q) (insert v e)).card := Finset.card_le_card hsub
    _ = (n - (r+1)).choose (q-r-1) := by
      rw [card_ordinary_star _ (by omega), hcard, Nat.sub_sub]
    _ ≤ n ^ (q-r-1) := (Nat.choose_le_pow ..).trans
      (Nat.pow_le_pow_left (Nat.sub_le ..) _)

theorem ordinary_face_count_lower {n r : ℕ} (hn : 2*r ≤ n) :
    (1 / ((2:ℝ)^r * r.factorial)) * (n:ℝ)^r ≤ (ordinary n r).card := by
  rw [card_ordinary]
  have hi : n ≤ 2*(n+1-r) := by omega
  have hhalf : (n:ℝ)/2 ≤ ((n+1-r : ℕ) : ℝ) := by
    have : (n:ℝ) ≤ 2 * ((n+1-r : ℕ) : ℝ) := by exact_mod_cast hi
    linarith
  calc
    _ = ((n:ℝ)/2)^r / r.factorial := by rw [div_pow]; ring
    _ ≤ _ := (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hhalf r)
        (Nat.cast_nonneg _)).trans (Nat.pow_le_choose ..)

theorem ordinary_minimum_lower_tail {q r : ℕ} (hrq : r < q)
    (psi err : ℝ) (hpsi : 0 < psi) (hpr : psi < r) (herr : 0 < err) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p : ℝ, 0 ≤ p → p ≤ rate (q-r) n (q-r).factorial (r-psi) →
      p<1 ∧ Bernoulli.prob (ordinary n q) p (fun H => ∀e∈ordinary n r,0<degree H e) ≤ err := by
  let b := 1 / ((2 : ℝ)^r * r.factorial)
  obtain ⟨N, hN⟩ := lowerTail_estimate (s := q-r) (c := ((q-r).factorial : ℝ)) (b := b)
    (by omega) hpsi hpr (by positivity) (by dsimp [b]; positivity) herr
  refine ⟨max N (2*r), ?_⟩
  intro n hn p hp hrate
  obtain ⟨hnN, hnr⟩ := max_le_iff.mp hn
  let D := (n-r).choose (q-r)
  have hdeg : ∀ e ∈ ordinary n r, (star (ordinary n q) e).card = D := by
    intro e he
    rw [card_ordinary_star _ (by rw [mem_ordinary.mp he]; omega), mem_ordinary.mp he]
  have hD : (D:ℝ) ≤ (n:ℝ)^(q-r) / (q-r).factorial := by
    apply (Nat.choose_le_pow_div ..).trans
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le ..)) _) (by positivity)
  have hcount := ordinary_face_count_lower hnr
  have hne : (ordinary n r).Nonempty := Finset.card_pos.mp (by
    rw [card_ordinary]; exact Nat.choose_pos (by omega))
  obtain ⟨hp', hest⟩ := hN n hnN _ D (n^(q-r-1)) p hp hrate hcount hD (by norm_cast)
  refine ⟨hp',?_⟩
  exact (no_isolated_prob_le_secondMoment hne hdeg
    (fun _ he _ hf h => ordinary_codegree_le he hf h hrq) hp hp').trans hest

/-- The ordinary lower tail holds along all orders, including the admissible ones. -/
theorem ordinary_lower_tail {q r lam : ℕ} (hrq : r < q) (hlam : 0 < lam)
    (psi err : ℝ) (hpsi : 0 < psi) (hpr : psi < r) (herr : 0 < err) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p : ℝ, 0 ≤ p → p ≤ rate (q-r) n (q-r).factorial (r-psi) →
      ordinaryProb q r lam n p ≤ err := by
  obtain ⟨N,hN⟩ := ordinary_minimum_lower_tail hrq psi err hpsi hpr herr
  refine ⟨N,fun n hn p hp hrate=>?_⟩
  obtain ⟨one,bound⟩ := hN n hn p hp hrate
  apply (Bernoulli.prob_mono_event hp one.le (fun H _ (h : Solvable (ordinary n r) lam H) e he=>
      hlam.trans_le (min_degree_of_solvable h e he))).trans
  exact bound

theorem partite_minimum_lower_tail {q r : ℕ} (hrq : r < q)
    (psi err : ℝ) (hpsi : 0 < psi) (hpr : psi < r) (herr : 0 < err) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p : ℝ, 0 ≤ p → p ≤ rate (q-r) n 1 (r-psi) →
      p<1 ∧ Bernoulli.prob (partite q n q) p (fun H => ∀e∈partite q n r,0<degree H e) ≤ err := by
  obtain ⟨N, hN⟩ := lowerTail_estimate (s := q-r) (c := 1) (b := 1)
    (by omega) hpsi hpr zero_lt_one zero_lt_one herr
  refine ⟨max N 1, ?_⟩
  intro n hn p hp hrate
  obtain ⟨hnN, hn1⟩ := max_le_iff.mp hn
  have hcount : n^r ≤ (partite q n r).card := by
    rw [card_partite]
    exact Nat.le_mul_of_pos_left _ (Nat.choose_pos hrq.le)
  have hne := Finset.card_pos.mp ((pow_pos (by omega : 0 < n) r).trans_le hcount)
  obtain ⟨hp', hest⟩ := hN n hnN (partite q n r).card (n^(q-r)) (n^(q-r-1)) p hp hrate
    (by rw [one_mul]; exact_mod_cast hcount) (by simp) (by norm_cast)
  refine ⟨hp',?_⟩
  apply (no_isolated_prob_le_secondMoment hne
    (fun _ h => card_partite_face_star h) (fun _ he _ hf h => ?_) hp hp').trans hest
  simpa [star_inter] using card_partite_codegree_le he hf h

/-- The partite lower tail, with n the size of each part. -/
theorem partite_lower_tail {q r lam : ℕ} (hrq : r < q) (hlam : 0 < lam)
    (psi err : ℝ) (hpsi : 0 < psi) (hpr : psi < r) (herr : 0 < err) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p : ℝ, 0 ≤ p → p ≤ rate (q-r) n 1 (r-psi) →
      partiteProb q r lam n p ≤ err := by
  obtain ⟨N,hN⟩ := partite_minimum_lower_tail hrq psi err hpsi hpr herr
  refine ⟨N,fun n hn p hp hrate=>?_⟩
  obtain ⟨one,bound⟩ := hN n hn p hp hrate
  apply (Bernoulli.prob_mono_event hp one.le (fun H _ (h : Solvable (partite q n r) lam H) e he=>
      hlam.trans_le (min_degree_of_solvable h e he))).trans
  exact bound

end DesignThresholds
