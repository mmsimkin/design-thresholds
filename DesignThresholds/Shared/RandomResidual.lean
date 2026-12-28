module

public import DesignThresholds.Shared.CommonResidual
public import DesignThresholds.Shared.RestrictionRate

@[expose] public section

/-! The random restriction and the common residual selection, §5, TeX 390–430. -/
noncomputable section
namespace DesignThresholds.Shared.Restriction.Input

open Bernoulli

variable {E I V : Type*} [DecidableEq E] [DecidableEq I] [DecidableEq V]

/-- A common residual and a nonempty family of genuine packings. The single
location set L and common deletion set Q apply to the whole selected family.
z is the weight available before pigeonholing, with all losses displayed. -/
structure Selection (F : Input E I) (bd : E → Finset V) (J : Finset V)
    (d : ℕ) (Λ z : ℝ) (H : Finset E) where
  Q : Finset E
  L : Finset I
  K : Finset V
  packings : Finset (Finset E)
  locations : L ⊆ F.slots
  residual : K ⊆ J
  live : packings.Nonempty
  size : K.card = (L.card - Q.card)*d
  mass : z ≤ (F.slots.card + 1 : ℕ) * ((F.slots.card.choose L.card : ℝ) *
    ((packings.card * (J.card.choose K.card : ℝ)) * Λ^L.card))
  original_word : ∀ P ∈ packings, ∃ M ∈ F.original, Q ∪ P ⊆ M
  geometry : ∀ P ∈ packings, F.slots \ P.image F.slot = L ∧ P.card + L.card = F.slots.card ∧
    Matching bd P ∧ Disjoint K (covered bd P) ∧ Disjoint (covered bd Q) (covered bd P) ∧
    covered bd P = J \ (K ∪ covered bd Q) ∧ Activates bd H P K

/-- Select the residual from any reached family of the stated mass. -/
theorem selection_of_mass_on (F : Input E I) (bd : E → Finset V) {J : Finset V} {d : ℕ}
    (uniform : ∀ e ∈ F.original.biUnion id, (bd e).card = d)
    (complete : ∀ M ∈ F.original, Matching bd M ∧ covered bd M = J)
    (b : Rates) {z : ℝ} {H : Finset E} (mass : F.reachesMass b z H) :
    Nonempty (Selection F bd J d b.Λ z H) := by
  obtain ⟨Q, W, live, run, mass⟩ := mass
  have parent (P : Finset E) (hp : P ∈ W) : ∃ M ∈ F.original, Q ∪ P ⊆ M := by
    obtain ⟨M, hm, incl, _⟩ := (run.invariant P hp).2 ∅ (Finset.empty_subset _) (by simp)
    exact ⟨M, hm, by simpa using incl⟩
  have equal : familyMass F.slots.card b.Λ W = ∑ P ∈ W, b.Λ^(F.slots \ P.image F.slot).card := by
    apply Finset.sum_congr rfl
    intro P hp
    obtain ⟨M, hm, hin⟩ := parent P hp
    have sub : P.image F.slot ⊆ F.slots := F.occupied M hm ▸
      Finset.image_mono F.slot (Finset.subset_union_right.trans hin)
    rw [Finset.card_sdiff_of_subset sub, Finset.card_image_of_injOn (run.uniqueSlots F.unique P hp)]
    rfl
  obtain ⟨L, hl, K, hk, A, ha, halive, hsize, hmass, geom⟩ := run.weighted_common_residual_on bd live uniform
    (fun M hm => ⟨(complete M hm).1, (complete M hm).2, F.occupied M hm, F.unique M hm⟩) b.hΛ.le
  exact ⟨⟨Q, L, K, A, hl, hk, halive, hsize, mass.trans (equal.le.trans hmass),
    fun P hp => parent P (ha hp), geom⟩⟩

/-- Selection for globally uniform boundaries. -/
theorem selection_of_mass (F : Input E I) (bd : E → Finset V) {J : Finset V} {d : ℕ}
    (uniform : ∀ e, (bd e).card = d)
    (complete : ∀ M ∈ F.original, Matching bd M ∧ covered bd M = J)
    (b : Rates) {z : ℝ} {H : Finset E} (mass : F.reachesMass b z H) :
    Nonempty (Selection F bd J d b.Λ z H) :=
  selection_of_mass_on F bd (fun e _ => uniform e) complete b mass

/-- The high-probability output of the full restriction followed by common-residual
selection, uniform in the input family. Every activation is a subset of a single
packing and every packing in this class uses the same residual K. -/
theorem uniform_selection (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ h₀ ≥ (4:ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (F : Input E I) (b : Rates)
      (bd : E → Finset V) (J : Finset V) (d : ℕ), (∀ e, (bd e).card = d) →
      (∀ M ∈ F.original, Matching bd M ∧ covered bd M = J) →
      F.slots.card ≤ N → h₀ ≤ b.h → Real.log b.h ≤ B * Real.log N → b.degree = b.Λ*b.h^8 →
      (∀ i, (F.pool i).card ≤ b.degree) → ∀ order : List I, order.Nodup → order.toFinset = F.slots →
      prob (F.original.biUnion id) b.p (fun H =>
        ¬ Nonempty (Selection F bd J d b.Λ (F.original.card * Real.exp (-(ε*N))) H)) ≤
        Real.exp (-((N:ℝ)^(1/3:ℝ))) := by
  classical
  obtain ⟨h₀, hh₀, N₀, tail⟩ := uniform_mass (E := E) (I := I) B hε
  refine ⟨h₀, hh₀, N₀, ?_⟩
  intro N hN F b bd J d uniform complete hm hh hlog hD degree order nd covers
  apply le_trans _ (tail N hN F b hm hh hlog hD degree order nd covers)
  rw [← expect_indicator, ← expect_indicator]
  apply expect_mono _ b.hp.le b.hp'
  intro H _
  let z := F.original.card * Real.exp (-(ε*N))
  by_cases mass : F.reachesMass b z H
  · have sel := selection_of_mass F bd uniform complete b mass
    change (if ¬ Nonempty (Selection F bd J d b.Λ z H) then 1 else 0 : ℝ) ≤ _
    simp [sel, z, mass]
  · change _ ≤ if ¬ F.reachesMass b z H then 1 else 0
    simp [mass]
    split_ifs <;> norm_num

/-- Enlarging the retained set preserves all the original exact witnesses. -/
def Selection.enlarge {F : Input E I} {bd : E → Finset V} {J : Finset V} {d : ℕ} {Λ z : ℝ}
    {H H' : Finset E} (s : Selection F bd J d Λ z H) (h : H ⊆ H') : Selection F bd J d Λ z H' :=
  { s with
    geometry := by
      intro P hp
      obtain ⟨loc, sz, hm, hk, hqp, hc, act⟩ := s.geometry P hp
      refine ⟨loc, sz, hm, hk, hqp, hc, ?_⟩
      intro S hs
      obtain ⟨T, hT, hm, hc⟩ := act S hs
      exact ⟨T,hT.trans h,hm,hc⟩ }

/-- A failure estimate proved on the original symbols applies to the full host. -/
theorem failure_on_host (F : Input E I) (host : Finset E) (sub : F.original.biUnion id ⊆ host)
    (b : Rates) (bd : E → Finset V) (J : Finset V) (d : ℕ) (z : ℝ) :
    prob host b.p (fun H => ¬ Nonempty (Selection F bd J d b.Λ z H)) ≤
      prob (F.original.biUnion id) b.p (fun H => ¬ Nonempty (Selection F bd J d b.Λ z H)) := by
  rw [prob_not, prob_not]
  exact sub_le_sub_left (prob_mono_universe sub b.hp.le b.hp'
    (fun _ _ h s => s.map (fun sel => sel.enlarge h))) 1

end DesignThresholds.Shared.Restriction.Input
