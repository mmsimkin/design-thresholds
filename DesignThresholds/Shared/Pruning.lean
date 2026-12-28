module

public import DesignThresholds.Shared.Extraction
public import DesignThresholds.Shared.Cost
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! Deterministic family restrictions for Proposition 7 (§5.1). -/

namespace DesignThresholds.Shared.Pruning

variable {E : Type*} [DecidableEq E]

/-- Edges that occur in some current packing. -/
def support (A : Finset (Finset E)) : Finset E := A.biUnion id

/-- The subfamily granting the request for `e`. -/
def containing (A : Finset (Finset E)) (e : E) := A.filter (e ∈ ·)

/-- Every request in the support retains at least the fraction `t` of the family. -/
def Stable (t : ℝ) (A : Finset (Finset E)) : Prop :=
  ∀ e ∈ support A, t * A.card ≤ ((containing A e).card : ℝ)

private theorem support_mono {A B : Finset (Finset E)} (h : A ⊆ B) : support A ⊆ support B := by
  intro e he
  obtain ⟨P, hp, he⟩ := Finset.mem_biUnion.mp he
  exact Finset.mem_biUnion.mpr ⟨P, h hp, he⟩

omit [DecidableEq E] in
private theorem cast_card_pos {A : Finset (Finset E)} (h : A.Nonempty) : 0 < (A.card : ℝ) := by
  exact_mod_cast Finset.card_pos.mpr h

/-- Repeatedly discard members containing a rare edge. The logarithmic loss is charged only
against the edges that actually disappear from the support. -/
theorem prune (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1/2) (A : Finset (Finset E)) (hA : A.Nonempty) :
    ∃ B ⊆ A, B.Nonempty ∧ Stable t B ∧
      Real.log A.card ≤ Real.log B.card + 2*t*((support A).card - ((support B).card : ℝ)) := by
  classical
  by_cases h : Stable t A
  · exact ⟨A, Finset.Subset.rfl, hA, h, by simp⟩
  unfold Stable at h
  push Not at h
  obtain ⟨e, he, hrare⟩ := h
  let C := A.filter (e ∉ ·)
  have sub : C ⊆ A := Finset.filter_subset ..
  have num : (containing A e).card + C.card = A.card :=
    Finset.card_filter_add_card_filter_not _
  have num' : ((containing A e).card : ℝ) + C.card = A.card := by exact_mod_cast num
  have ha := cast_card_pos hA
  have hc : 0 < (C.card : ℝ) := by nlinarith [mul_le_mul_of_nonneg_right ht' ha.le]
  have hc' : C.Nonempty := Finset.card_pos.mp (by exact_mod_cast hc)
  have hne : e ∉ support C := by
    intro he'
    obtain ⟨P, hp, heP⟩ := Finset.mem_biUnion.mp he'
    exact (Finset.mem_filter.mp hp).2 heP
  have dec : (support C).card < (support A).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨support_mono sub,
      fun eq => hne (eq ▸ he)⟩)
  have hlog : Real.log A.card - Real.log C.card ≤ 2*t := by
    rw [← Real.log_div ha.ne' hc.ne']
    apply (Real.log_le_sub_one_of_pos (div_pos ha hc)).trans
    rw [sub_le_iff_le_add, div_le_iff₀ hc]
    have hhalf : (A.card : ℝ) ≤ 2*C.card := by nlinarith [mul_le_mul_of_nonneg_right ht' ha.le]
    nlinarith [mul_le_mul_of_nonneg_left hhalf ht.le]
  obtain ⟨B, hs, hn, hb, hl⟩ := prune t ht ht' C hc'
  refine ⟨B, hs.trans sub, hn, hb, ?_⟩
  have hdec : ((support C).card : ℝ) + 1 ≤ (support A).card := by exact_mod_cast dec
  nlinarith [mul_le_mul_of_nonneg_left hdec ht.le]
termination_by (support A).card

/-- The state after all distinct requests `Q`, including any subsequently cancelled ones.
The initial family is `A`; the current family is `B`. -/
structure Service (t : ℝ) (A : Finset (Finset E)) (Q : Finset E) (B : Finset (Finset E)) : Prop where
  subfamily : B ⊆ A
  nonempty : B.Nonempty
  stable : Stable t B
  pinned : ∀ P ∈ B, Q ⊆ P
  cost : Real.log A.card ≤ Real.log B.card + Q.card * Real.log t⁻¹ +
    2*t*((support A).card - ((support B).card : ℝ))

/-- Initialize before any request; initial pruning is charged to the same budget. -/
theorem start {A : Finset (Finset E)} (hA : A.Nonempty) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) :
    ∃ B, Service t A ∅ B := by
  obtain ⟨B, hs, hn, hb, hl⟩ := prune t ht ht' A hA
  exact ⟨B, hs, hn, hb, fun _ _ => Finset.empty_subset _, by simpa using hl⟩

/-- Any supported edge can be requested adaptively. Repeated requests cost nothing.
All historical requests stay pinned across every successor. -/
theorem request {A B : Finset (Finset E)} {Q : Finset E} {t : ℝ}
    (h : Service t A Q B) (ht : 0 < t) (ht' : t ≤ 1/2) {e : E} (he : e ∈ support B) :
    ∃ C ⊆ B, Service t A (insert e Q) C := by
  classical
  by_cases hq : e ∈ Q
  · exact ⟨B, Finset.Subset.rfl, by simpa [Finset.insert_eq_of_mem hq] using h⟩
  let F := containing B e
  obtain ⟨P, hp, heP⟩ := Finset.mem_biUnion.mp he
  have hf : F.Nonempty := ⟨P, Finset.mem_filter.mpr ⟨hp, heP⟩⟩
  have sub : F ⊆ B := Finset.filter_subset ..
  have hb := cast_card_pos h.nonempty
  have hf' := cast_card_pos hf
  have hlog : Real.log B.card - Real.log F.card ≤ Real.log t⁻¹ := by
    rw [← Real.log_div hb.ne' hf'.ne']
    apply Real.log_le_log (div_pos hb hf')
    rw [div_le_iff₀ hf', ← div_eq_inv_mul, le_div_iff₀ ht]
    simpa [mul_comm] using h.stable e he
  obtain ⟨C, hs, hn, hc, hl⟩ := prune t ht ht' F hf
  refine ⟨C, hs.trans sub, (hs.trans sub).trans h.subfamily, hn, hc, ?_, ?_⟩
  · intro P hp
    exact Finset.insert_subset (Finset.mem_filter.mp (hs hp)).2 (h.pinned P (sub (hs hp)))
  · have hsub : ((support F).card : ℝ) ≤ (support B).card := by
      exact_mod_cast Finset.card_le_card (support_mono sub)
    rw [Finset.card_insert_of_notMem hq, Nat.cast_add, Nat.cast_one]
    nlinarith [h.cost, mul_le_mul_of_nonneg_left hsub ht.le]

/-- Choose one surviving witness for every subset of the historical requests, even if some
requests were cancelled. The retained completion can depend on the subset activated. -/
theorem common_witness {V : Type*} [DecidableEq V] (bd : E → Finset V)
    {A B : Finset (Finset E)} {Q retained : Finset E} {K : Finset V} {t : ℝ}
    (h : Service t A Q B) (activate : ∀ P ∈ A, Activates bd retained P K) :
    ∃ P ∈ B, Q ⊆ P ∧ ∀ S ⊆ Q, ∃ T ⊆ retained, Matching bd T ∧ covered bd T = K ∪ covered bd S := by
  obtain ⟨P, hp⟩ := h.nonempty
  exact ⟨P, hp, h.pinned P hp, fun S hs => activate P (h.subfamily hp) S (hs.trans (h.pinned P hp))⟩

/-- Remove the pins before estimating the entropy of the serving family. -/
def unpin (B : Finset (Finset E)) (Q : Finset E) := B.image (· \ Q)

/-- Removing common edges loses no information. -/
theorem card_unpin {B : Finset (Finset E)} {Q : Finset E} (pinned : ∀ P ∈ B, Q ⊆ P) :
    (unpin B Q).card = B.card := by
  apply Finset.card_image_of_injOn
  intro P hp P' hp' heq
  simpa only [Finset.sdiff_union_of_subset (pinned P hp),
    Finset.sdiff_union_of_subset (pinned P' hp')] using congrArg (· ∪ Q) heq

/-- Exact remaining edge support, including the case of an empty residual packing. -/
theorem support_unpin (B : Finset (Finset E)) (Q : Finset E) :
    support (unpin B Q) = support B \ Q := by
  ext e
  simp only [support, unpin, Finset.mem_biUnion, Finset.mem_image, id_eq,
    Finset.mem_sdiff]
  constructor
  · rintro ⟨_, ⟨P, hp, rfl⟩, he⟩
    obtain ⟨heP, heQ⟩ := Finset.mem_sdiff.mp he
    exact ⟨⟨P, hp, heP⟩, heQ⟩
  · rintro ⟨⟨P, hp, he⟩, heQ⟩
    exact ⟨P \ Q, ⟨P, hp, rfl⟩, Finset.mem_sdiff.mpr ⟨he, heQ⟩⟩

/-- The upper bound (entropy) with one error uniform over every finite candidate family in
`host`, including one consisting only of the empty matching. This is an explicit input. -/
def FixedCoverEntropy {V : Type*} [DecidableEq V] (bd : E → Finset V) (host : Finset E)
    (D d a error : ℝ) : Prop :=
  ∀ (F : Finset (Finset E)) (s : ℕ) (I : Finset V), F.Nonempty → support F ⊆ host →
    (∀ P ∈ F, Matching bd P ∧ P.card = s ∧ covered bd P = I) →
    Real.log F.card ≤ s * (Real.log D - d + 1) - a * (s * D - (support F).card) / D + error

/-- CONDITIONAL finite missing-support estimate of Proposition 7 for every service state.
The two entropy inputs concern the initial count and fixed-cover families respectively. -/
theorem missing_support {V : Type*} [DecidableEq V] (bd : E → Finset V)
    {A B : Finset (Finset E)} {Q host : Finset E} {J : Finset V} {m N : ℕ}
    {D d a u err₁ err₂ budget : ℝ} (hD : 0 < D) (hu : 0 < u) (ha : 0 < a - 2*u)
    (h : Service (u/D) A Q B) (hhost : support A ⊆ host)
    (hcap : (host.card : ℝ) ≤ N * D)
    (pack : ∀ P ∈ A, Matching bd P ∧ P.card = m ∧ covered bd P = J)
    (initial : m * (Real.log D - d + 1) - err₁ ≤ Real.log A.card)
    (entropy : FixedCoverEntropy bd host D d a err₂)
    (errors : a * ((N : ℝ) - m) + err₁ + err₂ ≤ (a - 2*u) * budget) :
    ((host \ support B).card : ℝ) / D ≤
      budget + (Real.log u⁻¹ + d - 1 + a) / (a - 2*u) * Q.card := by
  classical
  let F := unpin B Q
  have hsub := (support_mono h.subfamily).trans hhost
  have hFsub : support F ⊆ support B := by
    dsimp [F]; rw [support_unpin]; exact Finset.sdiff_subset
  have hFn : F.Nonempty := h.nonempty.image _
  obtain ⟨P₀, hp₀⟩ := h.nonempty
  have hkm : Q.card ≤ m := (Finset.card_le_card (h.pinned P₀ hp₀)).trans_eq (pack P₀ (h.subfamily hp₀)).2.1
  have upper := entropy F (m-Q.card) (J \ covered bd Q) hFn (hFsub.trans hsub) (by
    intro P hp
    obtain ⟨P', hp', rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hm, hn, hj⟩ := pack P' (h.subfamily hp')
    have hq := h.pinned P' hp'
    exact ⟨matching_subset bd hm Finset.sdiff_subset, by rw [Finset.card_sdiff_of_subset hq, hn],
      by rw [covered_sdiff bd hm hq, hj]⟩)
  have hcard : F.card = B.card := card_unpin h.pinned
  rw [hcard, Nat.cast_sub hkm] at upper
  have hloss : ((host \ support B).card : ℝ) + (support B).card = host.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hsub
  have hdiff : ((support A).card : ℝ) - (support B).card ≤ (host \ support B).card := by
    have hh : ((support A).card : ℝ) ≤ host.card := by exact_mod_cast Finset.card_le_card hhost
    linarith
  have hsupport : ((support F).card : ℝ) ≤ (support B).card := by exact_mod_cast Finset.card_le_card hFsub
  have hmiss : ((host \ support B).card : ℝ) / D - (N-m) - Q.card ≤
      (((m : ℝ)-Q.card)*D - (support F).card) / D := by
    rw [le_div_iff₀ hD]
    simp only [sub_mul, div_mul_cancel₀ _ hD.ne']
    linarith
  have hlog : Real.log (u/D)⁻¹ = Real.log D + Real.log u⁻¹ := by
    rw [inv_div, Real.log_div hD.ne' hu.ne', Real.log_inv]; ring
  apply lost_support (m := (m : ℝ)) (h := Real.log B.card) (L := Real.log D) (e₁ := err₁) (e₂ := err₂)
    (B := (N : ℝ)-m) _ _ ha errors
  · have hc := h.cost
    rw [hlog] at hc
    have charged := mul_le_mul_of_nonneg_left hdiff (show 0 ≤ 2*(u/D) by positivity)
    rw [show 2*(u/D)*((host \ support B).card : ℝ) = 2*u*(((host \ support B).card : ℝ)/D) by ring] at charged
    linarith only [initial, hc, charged]
  · have haa : 0 ≤ a := by linarith
    have hh := mul_le_mul_of_nonneg_left hmiss haa
    rw [mul_div_assoc] at upper
    linarith only [upper, hh]

end DesignThresholds.Shared.Pruning
