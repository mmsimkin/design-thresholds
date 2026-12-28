module

public import DesignThresholds.Shared.Extraction
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! The finite entropy reveal step in §5. Words are given equal weight; their
conditional symbol distribution need not be uniform. -/
noncomputable section
namespace DesignThresholds.Shared.Entropy

variable {A I E V : Type*} [DecidableEq I] [DecidableEq E]

/-- Add one term at each revealed slot, using the set of strictly earlier slots. -/
def revealSum (f : Finset I → I → ℝ) (seen : Finset I) : List I → ℝ
  | [] => 0
  | i :: rest => f seen i + revealSum f (insert i seen) rest

/-- The exact completion options at slot i consistent with the observed prefix of P. -/
def prefixClass (F : Finset A) (sym : A → I → E) (P : A) (seen : Finset I) :=
  F.filter (fun Q => ∀ j ∈ seen, sym Q j = sym P j)

def options (F : Finset A) (sym : A → I → E) (P : A) (seen : Finset I) (i : I) :=
  (prefixClass F sym P seen).image (fun Q => sym Q i)

private def cost (F : Finset A) (sym : A → I → E) (P : A) : List I → ℝ
  | [] => 0
  | i :: rest => Real.log (F.image (fun Q => sym Q i)).card +
      cost (F.filter (fun Q => sym Q i = sym P i)) sym P rest

private theorem prefix_cost (F : Finset A) (sym : A → I → E) (P : A)
    (seen : Finset I) (order : List I) :
    cost (prefixClass F sym P seen) sym P order =
      revealSum (fun J i => Real.log (options F sym P J i).card) seen order := by
  induction order generalizing seen with
  | nil => rfl
  | cons i rest ih =>
    have eq : (prefixClass F sym P seen).filter (fun Q => sym Q i = sym P i) =
        prefixClass F sym P (insert i seen) := by
      ext Q
      simp [prefixClass, and_left_comm, and_comm]
    simp only [cost, revealSum, options, eq, ih]

omit [DecidableEq I] in
private theorem kraft (F : Finset A) (sym : A → I → E) (order : List I)
    (separates : ∀ P ∈ F, ∀ Q ∈ F, (∀ i ∈ order, sym P i = sym Q i) → P = Q) :
    ∑ P ∈ F, Real.exp (-cost F sym P order) ≤ 1 := by
  classical
  induction order generalizing F with
  | nil =>
    have single := Finset.card_le_one.mpr (fun P hp Q hq => separates P hp Q hq (by simp))
    simpa [cost] using (Nat.cast_le.mpr single : (F.card:ℝ) ≤ (1:ℕ))
  | cons i rest ih =>
    by_cases empty : F = ∅
    · simp [empty]
    let keys := F.image (fun Q => sym Q i)
    have hk : 0 < (keys.card : ℝ) := Nat.cast_pos.mpr
      (Finset.card_pos.mpr ((Finset.ne_empty_iff_nonempty.mp empty).image _))
    rw [← Finset.sum_fiberwise_of_maps_to (t := keys) (g := fun Q => sym Q i)
      (fun Q hQ => Finset.mem_image_of_mem _ hQ)]
    calc
      _ ≤ ∑ _ ∈ keys, (keys.card : ℝ)⁻¹ := by
        apply Finset.sum_le_sum
        intro e _
        let G := F.filter (fun Q => sym Q i = e)
        have bound := ih G (by
          intro P hp Q hq same
          obtain ⟨hpF, hpe⟩ := Finset.mem_filter.mp hp
          obtain ⟨hqF, hqe⟩ := Finset.mem_filter.mp hq
          apply separates P hpF Q hqF
          intro j hj
          rcases List.mem_cons.mp hj with rfl | hj
          · exact hpe.trans hqe.symm
          · exact same j hj)
        have point (P : A) (hp : P ∈ G) :
            Real.exp (-cost F sym P (i::rest)) = (keys.card : ℝ)⁻¹ * Real.exp (-cost G sym P rest) := by
          have heq := (Finset.mem_filter.mp hp).2
          simp only [cost, heq, neg_add, Real.exp_add, Real.exp_neg, Real.exp_log hk, keys, G]
        rw [Finset.sum_congr rfl point, ← Finset.mul_sum]
        exact mul_le_of_le_one_right (inv_nonneg.mpr hk.le) bound
      _ = _ := by simp [nsmul_eq_mul, hk.ne']

/-- Entropy is at most the mean of the sum of log option counts. The order need
only separate the words at its end. Each term uses the actual prefix class. -/
theorem log_card_le_reveal (F : Finset A) (hne : F.Nonempty) (sym : A → I → E) (order : List I)
    (sep : ∀ P ∈ F, ∀ Q ∈ F, (∀ i ∈ order, sym P i = sym Q i) → P = Q) :
    Real.log F.card ≤ (∑ P ∈ F, revealSum (fun J i => Real.log (options F sym P J i).card) ∅ order) /
      F.card := by
  have hp : 0 < (F.card:ℝ) := Nat.cast_pos.mpr hne.card_pos
  have bound := kraft F sym order sep
  have hf (P : A) : Real.log F.card - cost F sym P order ≤
      F.card * Real.exp (-cost F sym P order) - 1 := by
    have log_bound := Real.log_le_sub_one_of_pos (mul_pos hp (Real.exp_pos (-cost F sym P order)))
    rwa [Real.log_mul hp.ne' (Real.exp_ne_zero _), Real.log_exp, ← sub_eq_add_neg] at log_bound
  have sum_bound := Finset.sum_le_sum (fun P (_ : P ∈ F) => hf P)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at sum_bound
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at sum_bound
  have eq (P : A) : cost F sym P order = revealSum (fun J i => Real.log (options F sym P J i).card) ∅ order := by
    have h := prefix_cost F sym P ∅ order
    simpa only [prefixClass, Finset.forall_mem_empty_iff, Finset.filter_true] using h
  simp_rw [eq] at sum_bound
  rw [le_div_iff₀ hp]
  have hg := mul_le_mul_of_nonneg_left bound hp.le
  simp_rw [eq] at hg
  linarith only [sum_bound, hg]

/-- The available real edges at a slot after revealing earlier matching edges. -/
def available [DecidableEq V] (F : Finset (Finset E)) (bd : E → Finset V) (slot : E → I)
    (P : Finset E) (seen : Finset I) (i : I) : Finset E :=
  (F.biUnion id).filter fun e => slot e = i ∧ ∀ f ∈ P, slot f ∈ seen → Disjoint (bd e) (bd f)

private def atSlot (slot : E → I) (P : Finset E) (i : I) := P.filter (fun e => slot e = i)

omit [DecidableEq E] in
private theorem atSlot_one (slot : E → I) {P : Finset E} (uniq : Set.InjOn slot (P : Set E))
    {e : E} (he : e ∈ P) {i : I} (hi : slot e = i) : atSlot slot P i = {e} := by
  ext x
  simp only [atSlot, Finset.mem_filter, Finset.mem_singleton]
  exact ⟨fun h => uniq h.1 he (h.2.trans hi.symm), fun h => h ▸ ⟨he, hi⟩⟩

variable [DecidableEq V]

private theorem options_le_available (F : Finset (Finset E)) (bd : E → Finset V) (slot : E → I)
    (matching : ∀ Q ∈ F, Matching bd Q) (uniq : ∀ Q ∈ F, Set.InjOn slot (Q : Set E))
    {P : Finset E} (hp : P ∈ F) {seen : Finset I} {i : I} (fresh : i ∉ seen)
    (full : ∀ Q ∈ F, i ∈ Q.image slot) :
    0 < (options F (atSlot slot) P seen i).card ∧
      (options F (atSlot slot) P seen i).card ≤ (available F bd slot P seen i).card := by
  have hpos : P ∈ prefixClass F (atSlot slot) P seen := Finset.mem_filter.mpr ⟨hp, fun _ _ => rfl⟩
  refine ⟨Finset.card_pos.mpr ⟨_, Finset.mem_image_of_mem _ hpos⟩, ?_⟩
  let C := available F bd slot P seen i
  have sub : options F (atSlot slot) P seen i ⊆ C.image (fun e => {e}) := by
    intro a ha
    obtain ⟨Q, hq, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hQ, same⟩ := Finset.mem_filter.mp hq
    obtain ⟨e, he, hi⟩ := Finset.mem_image.mp (full Q hQ)
    refine Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨Q, hQ, he⟩,
      hi, ?_⟩, (atSlot_one slot (uniq Q hQ) he hi).symm⟩
    intro f hf hs
    have hsame := same (slot f) hs
    have hf' : f ∈ atSlot slot Q (slot f) := hsame.symm ▸ Finset.mem_filter.mpr ⟨hf, rfl⟩
    apply Finset.disjoint_left.mpr
    intro v hv hw
    have h := matching Q hQ he (Finset.mem_filter.mp hf').1 hv hw
    exact fresh (hi ▸ h ▸ hs)
  exact (Finset.card_le_card sub).trans Finset.card_image_le

/-- In a matching family with common occupied slots, completion options may be
enlarged to support edges through the current slot disjoint from all previously
revealed edges. The complete slot order is arbitrary. -/
theorem matching_reveal (F : Finset (Finset E)) (hne : F.Nonempty) (bd : E → Finset V) (slot : E → I)
    (order : List I) (nd : order.Nodup) (matching : ∀ Q ∈ F, Matching bd Q)
    (occupied : ∀ Q ∈ F, Q.image slot = order.toFinset) (uniq : ∀ Q ∈ F, Set.InjOn slot (Q : Set E)) :
    Real.log F.card ≤ (∑ P ∈ F, revealSum (fun J i => Real.log (available F bd slot P J i).card) ∅ order) /
      F.card := by
  have sep : ∀ P ∈ F, ∀ Q ∈ F, (∀ i ∈ order, atSlot slot P i = atSlot slot Q i) → P = Q := by
    intro P hp Q hq same
    ext e
    constructor
    · intro he
      have h := same (slot e) (List.mem_toFinset.mp ((occupied P hp) ▸ Finset.mem_image_of_mem slot he))
      have hmem : e ∈ atSlot slot Q (slot e) := h ▸ Finset.mem_filter.mpr ⟨he, rfl⟩
      exact (Finset.mem_filter.mp hmem).1
    · intro he
      have h := same (slot e) (List.mem_toFinset.mp ((occupied Q hq) ▸ Finset.mem_image_of_mem slot he))
      have hmem : e ∈ atSlot slot P (slot e) := h.symm ▸ Finset.mem_filter.mpr ⟨he, rfl⟩
      exact (Finset.mem_filter.mp hmem).1
  apply (log_card_le_reveal F hne (atSlot slot) order sep).trans
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro P hp
  have compare (seen : Finset I) (rest : List I) (nd : rest.Nodup)
      (fresh : ∀ j ∈ rest, j ∉ seen) (full : ∀ j ∈ rest, j ∈ order) :
      revealSum (fun J i => Real.log (options F (atSlot slot) P J i).card) seen rest ≤
      revealSum (fun J i => Real.log (available F bd slot P J i).card) seen rest := by
    induction rest generalizing seen with
    | nil => rfl
    | cons i rest ih =>
      have pos := options_le_available F bd slot matching uniq hp (fresh i List.mem_cons_self)
        (fun Q hQ => (occupied Q hQ).symm ▸ List.mem_toFinset.mpr (full i List.mem_cons_self))
      apply add_le_add (Real.log_le_log (Nat.cast_pos.mpr pos.1) (Nat.cast_le.mpr pos.2))
      apply ih _ (List.nodup_cons.mp nd).2 _ (fun j hj => full j (List.mem_cons_of_mem _ hj))
      intro j hj
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun h => (List.nodup_cons.mp nd).1 (h ▸ hj), fresh j (List.mem_cons_of_mem _ hj)⟩
  exact compare _ _ nd (by simp) (fun _ hj => hj)

/-- Specialization to the fixed covered set of the entropy argument. Each support
edge has a unique distinguished vertex in U. Common occupancy and injectivity of
the slot assignment follow from the common coverage and the matching property. -/
theorem fixed_cover_reveal (F : Finset (Finset E)) (hne : F.Nonempty) (bd : E → Finset V)
    (slot : E → V) (U J : Finset V) (order : List V) (nd : order.Nodup)
    (enumerates : order.toFinset = J ∩ U) (matching : ∀ Q ∈ F, Matching bd Q)
    (coverage : ∀ Q ∈ F, covered bd Q = J)
    (one_slot : ∀ e ∈ F.biUnion id, slot e ∈ U ∧ slot e ∈ bd e ∧ ∀ v ∈ U, v ∈ bd e → v = slot e) :
    Real.log F.card ≤ (∑ P ∈ F, revealSum (fun S i => Real.log (available F bd slot P S i).card) ∅ order) /
      F.card := by
  apply matching_reveal F hne bd slot order nd matching
  · intro Q hQ
    rw [enumerates, ← coverage Q hQ]
    ext v
    constructor
    · intro hv
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
      have hs := one_slot e (Finset.mem_biUnion.mpr ⟨Q, hQ, he⟩)
      exact Finset.mem_inter.mpr ⟨(mem_covered bd).mpr ⟨e, he, hs.2.1⟩, hs.1⟩
    · intro hv
      obtain ⟨hc, hU⟩ := Finset.mem_inter.mp hv
      obtain ⟨e, he, hve⟩ := (mem_covered bd).mp hc
      have hs := one_slot e (Finset.mem_biUnion.mpr ⟨Q, hQ, he⟩)
      exact Finset.mem_image.mpr ⟨e, he, (hs.2.2 v hU hve).symm⟩
  · intro Q hQ e he f hf eq
    have h₁ := one_slot e (Finset.mem_biUnion.mpr ⟨Q, hQ, he⟩)
    have h₂ := one_slot f (Finset.mem_biUnion.mpr ⟨Q, hQ, hf⟩)
    exact matching Q hQ he hf h₁.2.1 (eq ▸ h₂.2.1)

end DesignThresholds.Shared.Entropy
