module

public import DesignThresholds.Shared.EntropyOrder
public import DesignThresholds.Shared.EntropyCandidates

@[expose] public section

/-! Finite Jensen averaging in the fixed-coverage entropy argument of §5. The
priority of the current slot is held fixed while averaging across slots, words,
and all the other priorities. -/
noncomputable section
namespace DesignThresholds.Shared.Entropy

variable {I W E V : Type*} [Fintype I] [DecidableEq I]

/-- The unnormalized sum at priority j of the current slot. -/
def fiberSum {L : ℕ} (slots : Finset I) (F : Finset W) (j : Fin L)
    (f : I → W → (I → Fin L) → ℝ) : ℝ :=
  ∑ i ∈ slots, ∑ P ∈ F, ∑ π ∈ Finset.univ.filter (fun π : I → Fin L => π i = j), f i P π

/-- Number of terms in each conditioning fiber for nonempty slots. The same expression
is zero for an empty slot set. -/
def fiberSize (slots : Finset I) (F : Finset W) (L : ℕ) : ℝ :=
  (slots.card : ℝ) * F.card * (L:ℝ)^(Fintype.card I - 1)

theorem fiberSum_const {L : ℕ} (slots : Finset I) (F : Finset W) (j : Fin L) (r : ℝ) :
    fiberSum slots F j (fun _ _ _ => r) = fiberSize slots F L * r := by
  have size (i : I) : (Finset.univ.filter (fun π : I → Fin L => π i = j)).card = L^(Fintype.card I - 1) :=
    by simpa using priority_count j i ∅ (Finset.notMem_empty _)
  simp only [fiberSum, fiberSize, Finset.sum_const, size, nsmul_eq_mul, Nat.cast_pow]
  ring

private theorem fiberSum_mono {L : ℕ} (slots : Finset I) (F : Finset W) (j : Fin L)
    {f g : I → W → (I → Fin L) → ℝ}
    (h : ∀ i ∈ slots, ∀ P ∈ F, ∀ π, π i = j → f i P π ≤ g i P π) :
    fiberSum slots F j f ≤ fiberSum slots F j g :=
  Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun P hp =>
    Finset.sum_le_sum fun π hπ => h i hi P hp π (Finset.mem_filter.mp hπ).2

private theorem all_fibers {L : ℕ} (slots : Finset I) (F : Finset W) (f : I → W → (I → Fin L) → ℝ) :
    ∑ j, fiberSum slots F j f = ∑ π, ∑ i ∈ slots, ∑ P ∈ F, f i P π := by
  unfold fiberSum
  calc
    _ = ∑ i ∈ slots, ∑ P ∈ F, ∑ π, f i P π := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro P _
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    _ = _ := by
      rw [Finset.sum_comm (s := (Finset.univ : Finset (I → Fin L)))]
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

/-- Upper-bound form of finite Jensen. a controls the mean in the fiber. -/
theorem fiber_log_le {L : ℕ} (slots : Finset I) (F : Finset W) (j : Fin L)
    (f : I → W → (I → Fin L) → ℝ) (hf : ∀ i ∈ slots, ∀ P ∈ F, ∀ π, π i = j → 0 < f i P π)
    {a : ℝ} (ha : 0 < a) (cap : fiberSum slots F j f ≤ fiberSize slots F L * a) :
    fiberSum slots F j (fun i P π => Real.log (f i P π)) ≤ fiberSize slots F L * Real.log a := by
  have tangent (i : I) (hi : i ∈ slots) (P : W) (hp : P ∈ F) (π : I → Fin L) (hj : π i = j) :
      Real.log (f i P π) ≤ Real.log a + f i P π / a - 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos (hf i hi P hp π hj) ha)
    rw [Real.log_div (hf i hi P hp π hj).ne' ha.ne'] at h
    linarith
  apply (fiberSum_mono slots F j tangent).trans
  have eq : fiberSum slots F j (fun i P π => Real.log a + f i P π / a - 1) =
      fiberSum slots F j (fun _ _ _ => Real.log a) + fiberSum slots F j f / a -
      fiberSum slots F j (fun _ _ _ => 1) := by
    simp [fiberSum, Finset.sum_sub_distrib, Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
  rw [eq, fiberSum_const, fiberSum_const, mul_one]
  linarith only [(div_le_iff₀ ha).mpr cap]

variable [DecidableEq E] [DecidableEq V]

omit [Fintype I] in
/-- Each packing's own symbol is available at any priority assignment. -/
theorem priorityCandidates_pos (F : Finset (Finset E)) (bd : E → Finset V) (slot : E → I)
    {P : Finset E} (hp : P ∈ F) (hm : Matching bd P) {i : I} (hi : i ∈ P.image slot)
    {α : Type*} [LinearOrder α] (π : I → α) : 0 < (priorityCandidates F bd slot π P i).card := by
  obtain ⟨e, he, hs⟩ := Finset.mem_image.mp hi
  refine Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨P, hp, he⟩, hs, ?_⟩⟩
  intro t ht higher
  apply Finset.disjoint_left.mpr
  intro v hv hw
  exact (ne_of_lt higher) (congrArg (fun x => π (slot x)) (hm he ht hv hw))

/-- Average the reveal inequality over all independent discrete priorities. Any upper
bound a(j) on the conditional mean candidate count may be used, uniformly over the
slot and packing. This permits empty slots. -/
theorem priority_jensen_bound {L : ℕ} (hL : 0 < L) (slots : Finset I)
    (F : Finset (Finset E)) (live : F.Nonempty) (bd : E → Finset V) (slot : E → I)
    (matching : ∀ P ∈ F, Matching bd P) (occupied : ∀ P ∈ F, P.image slot = slots)
    (uniq : ∀ P ∈ F, Set.InjOn slot (P : Set E)) (a : Fin L → ℝ)
    (cap : ∀ j, fiberSum slots F j (fun i P π => ((priorityCandidates F bd slot π P i).card : ℝ)) ≤
       fiberSize slots F L * a j) :
    Real.log F.card ≤ slots.card * (∑ j : Fin L, Real.log (a j)) / L := by
  classical
  by_cases empty : slots = ∅
  · simp only [empty, Finset.card_empty, Nat.cast_zero, zero_mul, zero_div]
    have h := priority_reveal F live bd slot slots (fun _ => (⟨0, hL⟩ : Fin L)) matching occupied uniq
    simpa [empty] using h
  have hs := Finset.ne_empty_iff_nonempty.mp empty
  let c (i : I) (P : Finset E) (π : I → Fin L) := ((priorityCandidates F bd slot π P i).card : ℝ)
  have hc (i : I) (hi : i ∈ slots) (P : Finset E) (hp : P ∈ F) (π : I → Fin L) : 1 ≤ c i P π := by
    dsimp [c]
    exact_mod_cast Nat.succ_le_of_lt (priorityCandidates_pos F bd slot hp (matching P hp) (occupied P hp ▸ hi) π)
  have hf : 0 < (F.card : ℝ) := Nat.cast_pos.mpr live.card_pos
  have hs' : 0 < (slots.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hL' : 0 < (L:ℝ) := Nat.cast_pos.mpr hL
  have fibers : 0 < fiberSize slots F L := by dsimp [fiberSize]; positivity
  have group (j : Fin L) : fiberSum slots F j (fun i P π => Real.log (c i P π)) ≤ fiberSize slots F L * Real.log (a j) := by
    have lo := fiberSum_mono slots F j (f := fun _ _ _ => 1) (g := c)
      (fun i hi P hp π _ => hc i hi P hp π)
    rw [fiberSum_const, mul_one] at lo
    have pos : 0 < a j := (mul_pos_iff_of_pos_left fibers).mp (fibers.trans_le (lo.trans (cap j)))
    exact fiber_log_le slots F j c (fun i hi P hp π _ => zero_lt_one.trans_le (hc i hi P hp π)) pos (cap j)
  have point (π : I → Fin L) : Real.log F.card * F.card ≤ ∑ i ∈ slots, ∑ P ∈ F, Real.log (c i P π) :=
    (le_div_iff₀ hf).mp (priority_reveal F live bd slot slots π matching occupied uniq)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun π _ => point π)
  have htotal := Finset.sum_le_sum (s := Finset.univ) (fun j _ => group j)
  rw [all_fibers, ← Finset.mul_sum] at htotal
  have bound := hsum.trans htotal
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at bound
  have hi : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨hs.choose⟩
  have poweq : (L:ℝ)^Fintype.card I = (L:ℝ)^(Fintype.card I - 1) * L := by
    conv_lhs => rw [show Fintype.card I = Fintype.card I - 1 + 1 by omega, pow_succ]
  rw [poweq] at bound
  unfold fiberSize at bound
  rw [le_div_iff₀ hL']
  apply le_of_mul_le_mul_left (a := F.card * (L:ℝ)^(Fintype.card I-1)) _ (by positivity)
  linarith only [bound]

/-- The same inequality with the actual conditional arithmetic means. -/
theorem priority_jensen {L : ℕ} (hL : 0 < L) (slots : Finset I)
    (F : Finset (Finset E)) (live : F.Nonempty) (bd : E → Finset V) (slot : E → I)
    (matching : ∀ P ∈ F, Matching bd P) (occupied : ∀ P ∈ F, P.image slot = slots)
    (uniq : ∀ P ∈ F, Set.InjOn slot (P : Set E)) :
    Real.log F.card ≤ slots.card * (∑ j : Fin L, Real.log
      (fiberSum slots F j (fun i P π => ((priorityCandidates F bd slot π P i).card : ℝ)) /
        fiberSize slots F L)) / L := by
  apply priority_jensen_bound hL slots F live bd slot matching occupied uniq
  intro j
  by_cases empty : slots = ∅
  · simp [empty, fiberSize, fiberSum]
  · have hn := (Finset.ne_empty_iff_nonempty.mp empty).card_pos
    have pos : 0 < fiberSize slots F L := by
      dsimp [fiberSize]
      exact mul_pos (mul_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr live.card_pos))
        (pow_pos (Nat.cast_pos.mpr hL) _)
    rw [mul_div_cancel₀ _ pos.ne']

end DesignThresholds.Shared.Entropy
