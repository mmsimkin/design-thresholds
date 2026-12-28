module

public import DesignThresholds.Shared.SingleStep

@[expose] public section

/-! A fresh one-slot sample gives a legal restriction step, including the fallback.
The fallback symbol is fixed before the sample. The grouped result is selected only
when it carries at least as much mass. -/
noncomputable section
namespace DesignThresholds.Shared.Restriction

open Bernoulli
variable {E I : Type*} [DecidableEq E] [DecidableEq I]

omit [DecidableEq I] in
private theorem output_transfer {slot : E → I} {i : I} {R R' : Finset E}
    {W : Finset (Finset E)} {op : Operation E} {P : Finset E}
    (agrees : ∀ e, slot e = i → e ∈ R → e ∈ R') (h : Output slot i R W op P) :
    Output slot i R' W op P := by
  cases h with
  | delete off atSlot parent => exact .delete off atSlot parent
  | star act off atSlot hit parent => exact .star act off atSlot (agrees _ atSlot hit) parent
  | optional act off he parent hf hit other =>
    exact .optional act off he parent hf (agrees _ hf hit) other

/-- Changing bits at unprocessed slots leaves the existing run valid. -/
theorem Run.congr_retained {slot : E → I} {R R' Q : Finset E} {original W : Finset (Finset E)}
    {O : Finset I} (run : Run slot R original O Q W)
    (agrees : ∀ e, slot e ∈ O → (e ∈ R ↔ e ∈ R')) : Run slot R' original O Q W := by
  induction run with
  | start => exact .start
  | @step O Q W i W' prev hi op outputs ih =>
    apply Run.step (ih fun e he => agrees e (Finset.mem_insert_of_mem he)) hi op
    intro P
    refine (outputs P).trans ⟨output_transfer ?_, output_transfer ?_⟩
    · intro e he
      exact (agrees e (he ▸ Finset.mem_insert_self _ _)).mp
    · intro e he
      exact (agrees e (he ▸ Finset.mem_insert_self _ _)).mpr

/-- Uniform one-slot estimate for a genuine nonempty run. A single deterministic
fallback symbol works for all samples. The chosen mass is always at least ΛZ/|U|.
The family attaining it is a legal successor after overwriting the fresh pool by H. -/
theorem Run.fresh_restriction {slot : E → I} {R Q : Finset E} {original W : Finset (Finset E)}
    {O : Finset I} {i : I} (run : Run slot R original O Q W) (fresh : i ∉ O)
    (uniq : ∀ M ∈ original, Set.InjOn slot (M : Set E)) (Wne : W.Nonempty)
    (U : Finset E) (here : ∀ x ∈ U, slot x = i) (full : ∀ P ∈ W, ∃ e ∈ U, e ∈ P)
    (complete : ∀ P ∈ W, ∀ e ∈ P, slot e = i → e ∈ U)
    (m : ℕ) (bound : ∀ P ∈ W, P.card ≤ m) {p h Z Λ : ℝ}
    (hp : 0 < p) (hp' : p ≤ 1) (hh : 2 ≤ h) (hz : 0 < Z) (hΛ : 0 ≤ Λ)
    (scale : p*Λ = h^8) (mass : familyMass m Λ W = Z) :
    ∃ e ∈ U, ∃ grouped : Finset E → Finset (Finset E),
      (∀ H ⊆ U, ∃ Q' W', W'.Nonempty ∧
        Run slot ((R \ U) ∪ H) original (insert i O) Q' W' ∧
        familyMass m Λ W' = max (familyMass m Λ (deletionFamily W e)) (familyMass m Λ (grouped H))) ∧
      Λ * Z ≤ U.card * familyMass m Λ (deletionFamily W e) ∧
      prob U p (fun H => 2*Z ≤ h*(Z - max (familyMass m Λ (deletionFamily W e))
        (familyMass m Λ (grouped H)))) ≤
        max (h * (1 + Real.exp 1 * h) * Real.exp (-h)) (16 / h^4) := by
  classical
  have hu := run.uniqueSlots uniq
  have hfull (P : Finset E) (hp : P ∈ W) : ∃ e ∈ P, slot e = i := by
    obtain ⟨e, he, heP⟩ := full P hp
    exact ⟨e, heP, here e he⟩
  let D := Grouping.ofWords slot i W hu hfull
  let large := D.keys.filter (fun T => h ≤ p*(D.symbols T).card)
  let grp (H : Finset E) := D.result (D.policy large H)
  let dmass (e : E) := familyMass m Λ (deletionFamily W e)
  have d := run.deletion_fallback fresh Wne m hΛ uniq bound here full
  obtain ⟨f, hf, _, _, hdf⟩ := d
  obtain ⟨e, he, hmax⟩ := U.exists_max_image dmass ⟨f, hf⟩
  rw [mass] at hdf
  have hdm := hdf.trans (mul_le_mul_of_nonneg_left (hmax f hf) (Nat.cast_nonneg _))
  have hh0 : 0 < h := by linarith
  have hΛp : 0 < Λ := by
    by_contra! hn
    rw [le_antisymm hn hΛ, mul_zero] at scale
    exact (ne_of_lt (pow_pos hh0 8)) scale
  have hdpos : 0 < dmass e := by
    by_contra! hn
    exact (not_lt_of_ge hdm) ((mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hn).trans_lt
      (mul_pos hΛp hz))
  have nonempty_of_mass (B : Finset (Finset E)) (pos : 0 < familyMass m Λ B) : B.Nonempty := by
    by_contra! hem
    simp [hem, familyMass] at pos
  refine ⟨e, he, grp, ?_, hdm, ?_⟩
  · intro H hH
    have prev : Run slot ((R \ U) ∪ H) original O Q W := run.congr_retained (by
      intro x hx
      have hU : x ∉ U := fun h => fresh (here x h ▸ hx)
      have noH : x ∉ H := fun h => hU (hH h)
      simp [hU, noH])
    by_cases choose : familyMass m Λ (grp H) ≤ dmass e
    · refine ⟨insert e Q, deletionFamily W e, nonempty_of_mass _ hdpos, ?_, (max_eq_left choose).symm⟩
      have out := deletion_outputs slot ((R \ U) ∪ H) W e hu
      rw [here e he] at out
      exact prev.step fresh (.delete e) out
    · refine ⟨Q, grp H, nonempty_of_mass _ (hdpos.trans (lt_of_not_ge choose)), ?_,
        (max_eq_right (le_of_not_ge choose)).symm⟩
      apply prev.step fresh (.groups (D.policy large H))
      apply D.outputs
      intro T ht act
      obtain ⟨x, hx, hr⟩ := D.policy_supported large H T ht act
      exact ⟨x, hx, Finset.mem_union_right _ hr⟩
  · change prob U p (fun H => 2*Z ≤ h*(Z - max (dmass e) (familyMass m Λ (grp H)))) ≤ _
    by_cases low : dmass e ≤ Z
    · have univ (T : Finset E) (_ : T ∈ D.keys) : D.symbols T ⊆ U := by
        intro x hx
        obtain ⟨_, hs, hP⟩ := Finset.mem_filter.mp hx
        exact complete _ hP x (Finset.mem_insert_self _ _) hs
      have tail := D.restriction_failure m hp hp' hh hz hΛ scale mass
        (Grouping.ofWords_bound hu hfull bound) U univ here (fun x hx => (hmax x hx).trans low)
      apply le_trans _ tail
      rw [← expect_indicator, ← expect_indicator]
      apply expect_mono U hp.le hp'
      intro H _
      by_cases bad : 2*Z ≤ h*(Z-max (dmass e) (familyMass m Λ (grp H)))
      · have bad' : 2*Z ≤ h*(Z - familyMass m Λ (grp H)) := bad.trans
          (mul_le_mul_of_nonneg_left (sub_le_sub_left (le_max_right _ _) _) hh0.le)
        change (if _ then 1 else 0 : ℝ) ≤ if 2*Z ≤ h*(Z-familyMass m Λ (grp H)) then 1 else 0
        simp [bad, bad']
      · simp [bad]
        split_ifs <;> norm_num
    · have impossible (H : Finset E) : ¬ 2*Z ≤ h*(Z-max (dmass e) (familyMass m Λ (grp H))) := by
        have h := lt_of_not_ge low
        have neg := mul_neg_of_pos_of_neg hh0 (sub_neg.mpr (h.trans_le (le_max_left _ (familyMass m Λ (grp H)))))
        linarith
      rw [← expect_indicator]
      simp_rw [ite_eq_right (impossible _)]
      rw [expect_const]
      exact (by positivity : (0:ℝ) ≤ 16/h^4).trans (le_max_right _ _)

end DesignThresholds.Shared.Restriction
