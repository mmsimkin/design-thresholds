module

public import DesignThresholds.Shared.Grouping

@[expose] public section

/-! The one-slot mass estimate from both size regimes, with explicit constants. -/
noncomputable section
namespace DesignThresholds.Shared.Restriction

open Bernoulli
variable {E I : Type*} [DecidableEq E] [DecidableEq I]

namespace Grouping
variable {slot : E → I} {i : I} {W : Finset (Finset E)}

/-- Every genuine key of a family of words of size at most m has fewer than m entries. -/
theorem ofWords_bound (uniq : ∀ P ∈ W, Set.InjOn slot (P : Set E))
    (full : ∀ P ∈ W, ∃ e ∈ P, slot e = i) {m : ℕ} (bound : ∀ P ∈ W, P.card ≤ m) :
    ∀ T ∈ (Grouping.ofWords slot i W uniq full).keys, T.card < m := by
  intro T ht
  obtain ⟨P, hp, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨e, he, hs⟩ := full P hp
  have sub : key slot i P ⊂ P := Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, by
    intro eq
    have h : e ∈ key slot i P := eq.symm ▸ he
    exact (Finset.mem_filter.mp h).2 hs⟩
  exact (Finset.card_lt_card sub).trans_le (bound P hp)

/-- The deletion option for x has weight exactly Λ times the total load of x. -/
theorem delete_load (D : Grouping slot i W) {x : E} (hx : slot x = i) (m : ℕ) (Λ : ℝ)
    (bound : ∀ T ∈ D.keys, T.card < m) :
    familyMass m Λ (deletionFamily W x) = Λ * load D.keys D.symbols (parentWeight m Λ) x := by
  let g := fun T => if x ∈ D.symbols T then GroupAction.star else .reject
  have eq : D.result g = deletionFamily W x := by
    ext T
    constructor
    · intro h
      obtain ⟨U, hu, ht⟩ := Finset.mem_biUnion.mp h
      by_cases hmem : x ∈ D.symbols U
      · have hU : T = U := by simpa [g, hmem, batch] using ht
        subst U
        have hP := (D.input _).mpr ⟨T, hu, x, hmem, rfl⟩
        have hnot : x ∉ T := fun ht => D.off T hu x ht hx
        exact Finset.mem_image.mpr ⟨insert x T, Finset.mem_filter.mpr ⟨hP, Finset.mem_insert_self _ _⟩,
          Finset.erase_insert hnot⟩
      · simp [g, hmem, batch] at ht
    · intro ht
      obtain ⟨P, hp, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hpW, hxP⟩ := Finset.mem_filter.mp hp
      obtain ⟨U, hu, e, he, rfl⟩ := (D.input P).mp hpW
      have hxe := (Finset.mem_insert.mp hxP).resolve_right (fun h => D.off U hu x h hx)
      subst e
      have hnot : x ∉ U := fun h => D.off U hu x h hx
      exact Finset.mem_biUnion.mpr ⟨U, hu, by simp [g, he, batch, hnot]⟩
  rw [← eq, D.mass_result _ m Λ bound, load, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T _
  by_cases hs : x ∈ D.symbols T <;> simp [g, hs]

private theorem prob_le_of_imp {Q : Finset E} {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {a b : Finset E → Prop} (h : ∀ H, a H → b H) : prob Q p a ≤ prob Q p b := by
  classical
  rw [← expect_indicator, ← expect_indicator]
  apply expect_mono Q hp hp'
  intro H _
  by_cases ha : a H
  · simp [ha, h H ha]
  · by_cases hb : b H <;> simp [ha, hb]

/-- Sample the symbols of one slot. If global deletion never attains the input mass,
the group policy loses at least 2Z/h with probability at most the maximum of the
two finite error bounds. The classification is by p|A| ≥ h. -/
theorem restriction_failure (D : Grouping slot i W) (m : ℕ) {p h Z Λ : ℝ}
    (hp : 0 < p) (hp' : p ≤ 1) (hh : 2 ≤ h) (hz : 0 < Z) (hΛ : 0 ≤ Λ)
    (scale : p * Λ = h^8) (mass : familyMass m Λ W = Z)
    (bound : ∀ T ∈ D.keys, T.card < m) (U : Finset E)
    (univ : ∀ T ∈ D.keys, D.symbols T ⊆ U) (here : ∀ x ∈ U, slot x = i)
    (fallback : ∀ x ∈ U, familyMass m Λ (deletionFamily W x) ≤ Z) :
    let large := D.keys.filter (fun T => h ≤ p * (D.symbols T).card)
    prob U p (fun H => 2*Z ≤ h * (Z - familyMass m Λ (D.result (D.policy large H)))) ≤
      max (h * (1 + Real.exp 1 * h) * Real.exp (-h)) (16 / h^4) := by
  let large := D.keys.filter (fun T => h ≤ p * (D.symbols T).card)
  let small := D.keys \ large
  let w := parentWeight (E := E) m Λ
  let Y := hitWeight small D.symbols w
  let S := groupMass small D.symbols w
  let B := groupMass large D.symbols w
  let L := largeLoss large D.symbols w
  let out := fun H => familyMass m Λ (D.result (D.policy large H))
  change prob U p (fun H => 2*Z ≤ h*(Z-out H)) ≤ _
  have hl : large ⊆ D.keys := Finset.filter_subset _ _
  have hs : small ⊆ D.keys := Finset.sdiff_subset
  have weights (T : Finset E) : 0 ≤ w T := pow_nonneg hΛ _
  have nn (F : Finset (Finset E)) : 0 ≤ groupMass F D.symbols w :=
    Finset.sum_nonneg fun T _ => mul_nonneg (weights T) (Nat.cast_nonneg _)
  have nnY (H : Finset E) : 0 ≤ Y H := by
    dsimp [Y]
    rw [hitWeight_eq]
    exact Finset.sum_nonneg fun T _ => by split_ifs <;> simp_all
  have hsB : S + B = Z := by
    rw [← mass, D.input_mass m Λ bound]
    exact Finset.sum_sdiff hl
  have step (H : Finset E) : out H = B - L H + Λ * Y H := D.policy_mass m Λ bound large hl H
  have hh1 : 1 ≤ h := by linarith
  have hh0 : 0 < h := by linarith
  by_cases low : h*S ≤ Z
  · apply le_trans _ (le_max_left _ _)
    apply le_trans _ (large_failure hp.le hp' hh1 hz large D.symbols w
      (fun T ht => univ T (hl ht)) (fun T _ => weights T) (fun _ ht => (Finset.mem_filter.mp ht).2)
      (by linarith only [hsB, nn small] : B ≤ Z))
    apply prob_le_of_imp hp.le hp'
    intro H hH
    rw [step] at hH
    have hn := mul_nonneg hh0.le (mul_nonneg hΛ (nnY H))
    linarith only [low, hH, hn, congrArg (fun a => h*a) hsB]
  · apply le_trans _ (le_max_right _ _)
    have sz : ∀ T ∈ small, p * (D.symbols T).card ≤ h := by
      intro T ht
      have hd := Finset.mem_sdiff.mp ht
      exact le_of_not_ge (fun h => hd.2 (Finset.mem_filter.mpr ⟨hd.1, h⟩))
    have ms : p*Z ≤ 2*h^2 * expect U p Y := by
      have u := small_mean hp.le hp' hh1 small D.symbols w (fun T ht => univ T (hs ht))
        (fun T _ => weights T) sz
      have v := mul_le_mul_of_nonneg_left u hh0.le
      have t := mul_le_mul_of_nonneg_left (le_of_not_ge low) hp.le
      change _ ≤ h*(2*h*expect U p Y) at v
      change _ ≤ p*(h*groupMass small D.symbols w) at t
      linarith only [v, t]
    have ms₂ : 2*Z ≤ Λ * expect U p Y := by
      have hloss := mul_le_mul_of_nonneg_left ms hΛ
      have scal := congrArg (fun a => a*Z) scale
      have h4 : 4*h^2 ≤ h^8 := by
        have h6 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hh 6
        nlinarith only [mul_le_mul_of_nonneg_right h6 (sq_nonneg h), sq_nonneg h]
      apply le_of_mul_le_mul_left (a := 2*h^2) _ (by positivity)
      linarith only [hloss, scal, mul_le_mul_of_nonneg_right h4 hz.le]
    have cap (x : E) (hx : x ∈ U) : h^8 * load small D.symbols w x ≤ p*Z := by
      rw [← scale, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hp.le
      obtain h := fallback x hx
      rw [D.delete_load (here x hx) m Λ bound] at h
      apply le_trans _ h
      apply mul_le_mul_of_nonneg_left _ hΛ
      exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun T _ _ => by split_ifs <;> simp_all)
    apply le_trans _ (small_failure hp hp' hh1 hz small D.symbols w
      (fun T ht => univ T (hs ht)) (fun T _ => weights T) sz (le_of_not_ge low)
      (by linarith only [hsB, nn large] : S ≤ Z) cap)
    apply prob_le_of_imp hp.le hp'
    intro H hH
    rw [step] at hH
    have hL : L H ≤ B := by
      apply Finset.sum_le_sum
      intro T _
      split_ifs
      · simp
      · simp [mul_nonneg (weights T) (Nat.cast_nonneg _)]
    by_contra! hgt
    change expect U p Y < 2*Y H at hgt
    have hlpos : 0 < Λ := by
      by_contra! hn
      have heq := le_antisymm hn hΛ
      rw [heq, mul_zero] at scale
      exact (ne_of_lt (pow_pos hh0 8)) scale
    have better := mul_lt_mul_of_pos_left hgt hlpos
    have positive := mul_pos hh0 (show 0 < Λ * Y H - Z by linarith only [better, ms₂])
    have more := mul_nonneg hh0.le (sub_nonneg.mpr hL)
    linarith only [hH, positive, more, hz]

end Grouping
end DesignThresholds.Shared.Restriction
