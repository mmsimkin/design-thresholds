module

public import DesignThresholds.Shared.Restriction
public import DesignThresholds.Shared.RestrictionMass
public import Mathlib.Data.Finset.Max

@[expose] public section

/-! The deterministic fallback at one step of §5. Its output is a genuine global
deletion and has exactly the weight of the selected symbol fiber multiplied by Λ. -/

noncomputable section
namespace DesignThresholds.Shared.Restriction

variable {E I : Type*} [DecidableEq E] [DecidableEq I]

/-- All occupied unprocessed slots remain filled in each surviving word. -/
theorem Run.unprocessed {slot : E → I} {original W : Finset (Finset E)}
    {R Q : Finset E} {O U : Finset I} (run : Run slot R original O Q W)
    (initial : ∀ M ∈ original, U ⊆ M.image slot) :
    ∀ P ∈ W, U \ O ⊆ P.image slot := by
  induction run with
  | start => simpa using initial
  | @step O Q W i W' _ _ op outputs ih =>
    intro P hP j hj
    obtain ⟨hjU, hjO⟩ := Finset.mem_sdiff.mp hj
    have hjo : j ∈ U \ O := Finset.mem_sdiff.mpr ⟨hjU, fun h => hjO (Finset.mem_insert_of_mem h)⟩
    have hji : j ≠ i := fun h => hjO (h ▸ Finset.mem_insert_self _ _)
    cases (outputs P).mp hP with
    | delete _ atSlot parent | star _ _ atSlot _ parent =>
      have hm := ih _ parent hjo
      rw [Finset.image_insert] at hm
      exact (Finset.mem_insert.mp hm).resolve_left (fun h => hji (h.trans atSlot))
    | optional _ _ _ parent _ _ _ => exact ih _ parent hjo

/-- Keep the words with the chosen symbol, then erase that symbol in every survivor. -/
def deletionFamily (W : Finset (Finset E)) (e : E) : Finset (Finset E) :=
  (W.filter fun P => e ∈ P).image (fun P => P.erase e)

omit [DecidableEq I] in
theorem deletion_outputs (slot : E → I) (R : Finset E) (W : Finset (Finset E)) (e : E)
    (uniq : ∀ P ∈ W, Set.InjOn slot (P : Set E)) (T : Finset E) :
    T ∈ deletionFamily W e ↔ Output slot (slot e) R W (.delete e) T := by
  constructor
  · rintro ht
    obtain ⟨P, hp, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hpW, heP⟩ := Finset.mem_filter.mp hp
    exact Output.delete (fun x hx he => (Finset.mem_erase.mp hx).1
      (uniq P hpW (Finset.mem_erase.mp hx).2 heP he)) rfl (by simpa [Finset.insert_erase heP])
  · intro h
    cases h with
    | delete off _ parent =>
      have he : e ∉ T := fun h => off e h rfl
      exact Finset.mem_image.mpr ⟨insert e T,
        Finset.mem_filter.mpr ⟨parent, Finset.mem_insert_self _ _⟩, Finset.erase_insert he⟩

/-- Weight in a family with m occupied input slots. When the visible symbols lie in
these slots and are distinct there, m−|P| counts exactly the stars and deletions. -/
def wordWeight (m : ℕ) (Λ : ℝ) (P : Finset E) := Λ ^ (m - P.card)

def familyMass (m : ℕ) (Λ : ℝ) (W : Finset (Finset E)) := ∑ P ∈ W, wordWeight m Λ P

theorem deletion_mass (m : ℕ) (Λ : ℝ) (W : Finset (Finset E)) (e : E)
    (bound : ∀ P ∈ W, P.card ≤ m) :
    familyMass m Λ (deletionFamily W e) = Λ * familyMass m Λ (W.filter (fun P => e ∈ P)) := by
  unfold familyMass deletionFamily
  rw [Finset.sum_image, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro P hP
    obtain ⟨hW, he⟩ := Finset.mem_filter.mp hP
    have hp := bound P hW
    have hpos : 0 < P.card := Finset.card_pos.mpr ⟨e, he⟩
    rw [wordWeight, wordWeight, Finset.card_erase_of_mem he, show m - (P.card - 1) = m-P.card+1 by omega,
      pow_succ, mul_comm]
  · intro P hp T ht eq
    simpa only [Finset.insert_erase (Finset.mem_filter.mp hp).2,
      Finset.insert_erase (Finset.mem_filter.mp ht).2] using congrArg (insert e) eq

/-- A fresh occupied slot with at most |A| possible symbols permits a global deletion
whose output has at least Λ/|A| times the mass. The division-free form handles Λ=0. -/
theorem Run.deletion_fallback {slot : E → I} {original W : Finset (Finset E)}
    {R Q A : Finset E} {O : Finset I} {i : I} (run : Run slot R original O Q W)
    (fresh : i ∉ O) (nonempty : W.Nonempty) (m : ℕ) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (uniq : ∀ M ∈ original, Set.InjOn slot (M : Set E)) (bound : ∀ P ∈ W, P.card ≤ m)
    (atSlot : ∀ e ∈ A, slot e = i) (occupied : ∀ P ∈ W, ∃ e ∈ A, e ∈ P) :
    ∃ e ∈ A, (deletionFamily W e).Nonempty ∧
      Run slot R original (insert i O) (insert e Q) (deletionFamily W e) ∧
      Λ * familyMass m Λ W ≤ A.card * familyMass m Λ (deletionFamily W e) := by
  classical
  let fiber (e : E) := W.filter (fun P => e ∈ P)
  let B := A.filter (fun e => (fiber e).Nonempty)
  have hb : B.Nonempty := by
    obtain ⟨P, hp⟩ := nonempty
    obtain ⟨e, he, heP⟩ := occupied P hp
    exact ⟨e, Finset.mem_filter.mpr ⟨he, P, Finset.mem_filter.mpr ⟨hp, heP⟩⟩⟩
  obtain ⟨e, he, hmax⟩ := B.exists_max_image (fun x => familyMass m Λ (fiber x)) hb
  obtain ⟨heA, hne⟩ := Finset.mem_filter.mp he
  have hslot := atSlot e heA
  have hsum : familyMass m Λ W ≤ ∑ x ∈ A, familyMass m Λ (fiber x) := by
    unfold familyMass fiber
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro P hp
    obtain ⟨x, hxA, hxP⟩ := occupied P hp
    calc
      wordWeight m Λ P = (if x ∈ P then wordWeight m Λ P else 0) := by simp [hxP]
      _ ≤ _ := Finset.single_le_sum (f := fun y => if y ∈ P then wordWeight m Λ P else 0) (fun y _ => by split_ifs <;> simp [wordWeight, pow_nonneg hΛ]) hxA
  have hmax' : ∀ x ∈ A, familyMass m Λ (fiber x) ≤ familyMass m Λ (fiber e) := by
    intro x hx
    by_cases hf : (fiber x).Nonempty
    · exact hmax x (Finset.mem_filter.mpr ⟨hx, hf⟩)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hf]
      apply (show familyMass m Λ ∅ = 0 by simp [familyMass]).le.trans
      exact Finset.sum_nonneg (fun _ _ => pow_nonneg hΛ _)
  have htotal := hsum.trans (Finset.sum_le_sum hmax')
  simp only [Finset.sum_const, nsmul_eq_mul] at htotal
  have hd := deletion_outputs slot R W e (run.uniqueSlots uniq)
  rw [hslot] at hd
  obtain ⟨P, hp⟩ := hne
  refine ⟨e, heA, ⟨_, Finset.mem_image_of_mem _ hp⟩, run.step fresh (.delete e) hd, ?_⟩
  rw [deletion_mass m Λ W e bound]
  linarith only [mul_le_mul_of_nonneg_left htotal hΛ]

end DesignThresholds.Shared.Restriction
