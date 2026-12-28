module

public import DesignThresholds.LowerTail
public import DesignThresholds.Monotone
public import DesignThresholds.Robust

@[expose] public section

/-! Theorem 2 implies Theorem 1 by specializing the robust data to the complete complex. -/

open Filter Topology

namespace DesignThresholds

private theorem sharp_of_complete {s r : ℕ} {c psi err : ℝ} {success : ℕ → ℝ → ℝ} {valid : ℕ → Prop}
    (hc : 0 ≤ c) (hpsi : 0 < psi) (herr : 0 < err)
    (mono : ∀ n (p t : ℝ), 0 ≤ p → p ≤ t → t ≤ 1 → success n p ≤ success n t)
    (lower : ∃ N : ℕ, ∀ n ≥ N, ∀ p : ℝ, 0 ≤ p → p ≤ rate s n c (r-psi) → success n p ≤ err)
    (upper : ∃ N : ℕ, ∀ n ≥ N, valid n →
      1 - Real.exp (-(psi/2) * Real.log n) ≤ success n (rate s n c (r+psi/2+psi/2))) :
    ∃ N : ℕ, ∀ n ≥ N, valid n → SharpAt s r n c psi err (success n) := by
  obtain ⟨N₁, h₁⟩ := lower
  obtain ⟨N₂, h₂⟩ := upper
  have lim : Tendsto (fun n : ℕ => Real.exp (-(psi/2) * Real.log n)) atTop (𝓝 0) := by
    exact Real.tendsto_exp_atBot.comp ((Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop_of_neg (by linarith : -(psi/2) < 0))
  obtain ⟨N₃, h₃⟩ := eventually_atTop.mp (lim.eventually_lt_const herr)
  refine ⟨max 1 (max N₁ (max N₂ N₃)), ?_⟩
  intro n hn hadm p hp hp'
  refine ⟨h₁ n (by omega) p hp, ?_⟩
  intro ht
  have hl := h₂ n (by omega) hadm
  have he := h₃ n (by omega)
  rw [show (r : ℝ)+psi/2+psi/2 = r+psi by ring] at hl
  have hr : 0 ≤ rate s n c (r+psi) := by
    have hlog := Real.log_nonneg (show 1 ≤ (n : ℝ) by exact_mod_cast (by omega : 1 ≤ n))
    unfold rate
    positivity
  apply le_trans _ (mono n _ p hr ht hp')
  linarith only [he, hl]

/-- CONDITIONAL ordinary conclusion of Theorem 1, using the ordinary robust theorem alone. -/
theorem ordinarySharp_of_robust {q r lam : ℕ} (hr : 1 ≤ r) (hrq : r < q) (hlam : 1 ≤ lam)
    (robust : Robust.OrdinaryInput q r lam) : OrdinarySharp q r lam := by
  intro psi hpsi hpr err herr
  apply sharp_of_complete (by positivity) hpsi herr _ (ordinary_lower_tail hrq hlam psi err hpsi hpr herr)
    (Robust.ordinary_complete hr hrq robust (a := psi/2) (slack := psi/2) (by positivity) (by positivity))
  intro n p t hp hpt ht
  exact Bernoulli.prob_mono_param _ hp hpt ht (fun _ _ sub hs => solvable_mono sub hs)

/-- CONDITIONAL partite conclusion of Theorem 1, using the partite robust theorem alone. -/
theorem partiteSharp_of_robust {q r lam : ℕ} (hr : 1 ≤ r) (hrq : r < q) (hlam : 1 ≤ lam)
    (robust : Robust.PartiteInput q r lam) : PartiteSharp q r lam := by
  intro psi hpsi hpr err herr
  obtain ⟨N, hN⟩ := Robust.partite_complete hr hrq robust (a := psi/2) (slack := psi/2) (by positivity) (by positivity)
  obtain ⟨N', hN'⟩  := sharp_of_complete (s := q-r) (r := r) (success := partiteProb q r lam) (valid := fun _ => True) (by norm_num : (0 : ℝ) ≤ 1) hpsi herr
    (fun n _ _ hp hpt ht => Bernoulli.prob_mono_param (partite q n q) (A := Solvable (partite q n r) lam) hp hpt ht (fun _ _ sub hs => solvable_mono sub hs))
    (partite_lower_tail hrq hlam psi err hpsi hpr herr) ⟨N, fun n hn _ => hN n hn⟩
  exact ⟨N', fun n hn => hN' n hn trivial⟩

/-- CONDITIONAL reduction of the unchanged `MainTarget` to Theorem 2 in both settings. -/
theorem mainTarget_of_robust
    (ordinary : ∀ q r lam : ℕ, 1 ≤ r → r < q → 1 ≤ lam → Robust.OrdinaryInput q r lam)
    (partite : ∀ q r lam : ℕ, 1 ≤ r → r < q → 1 ≤ lam → Robust.PartiteInput q r lam) : MainTarget := by
  intro q r lam hr hrq hlam
  exact ⟨ordinarySharp_of_robust hr hrq hlam (ordinary q r lam hr hrq hlam),
    partiteSharp_of_robust hr hrq hlam (partite q r lam hr hrq hlam)⟩

end DesignThresholds
