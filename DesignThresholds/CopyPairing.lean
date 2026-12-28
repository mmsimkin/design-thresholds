module

public import DesignThresholds.PrivateCopies
public import DesignThresholds.BoundedFilling
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-! Opposite copies and facewise pairing for the two rooted absorber states. -/
namespace DesignThresholds.Template.Copies
open Signed
variable {V : Type*} [DecidableEq V]

/-- A distinct occurrence for every unit of absolute filling multiplicity. -/
def occurrences (U : Finset V) (q : ℕ) (w : Weights V) : Finset (Finset V × ℕ) :=
  (U.powersetCard q).biUnion fun t => (Finset.range (w t).natAbs).image (Prod.mk t)

theorem count_occurrences (U : Finset V) (q : ℕ) (w : Weights V) (p : Finset V → Prop)
    [DecidablePred p] :
    ((occurrences U q w).filter fun t => p t.1).card =
    ∑ t ∈ (U.powersetCard q).filter p, (w t).natAbs := by
  classical
  let H := (U.powersetCard q).filter p
  have eq : (occurrences U q w).filter (fun t => p t.1) =
      H.biUnion (fun t => (Finset.range (w t).natAbs).image (Prod.mk t)) := by
    ext z
    rcases z with ⟨t,i⟩
    simp [occurrences,H,and_assoc,and_left_comm,and_comm]
  rw [eq, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun t _ => by
      rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2),Finset.card_range]
  · intro t _ u _ ne
    apply Finset.disjoint_left.mpr
    intro z h1 h2
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp h2
    exact ne (congrArg Prod.fst eq).symm

/-- The positive tokens comprise the opposite copies of negative coefficients
and the actual face, if present. All pairings respect the underlying face. -/
theorem pair_at (U : Finset V) (q : ℕ) (w : Weights V)
    (J : Finset (Finset V)) (f : Finset V) (row : project U q w f = indicator J f) :
    let neg := (occurrences U q w).filter fun t => f ⊆ t.1 ∧ 0 < w t.1
    let pos := (occurrences U q w).filter fun t => f ⊆ t.1 ∧ w t.1 < 0
    let tokens := pos.image some ∪ (if f∈J then {none} else ∅)
    Nonempty (tokens ≃ neg) := by
  classical
  dsimp only
  let neg := (occurrences U q w).filter fun t => f ⊆ t.1 ∧ 0 < w t.1
  let pos := (occurrences U q w).filter fun t => f ⊆ t.1 ∧ w t.1 < 0
  have signed : (neg.card:ℤ) - pos.card = project U q w f := by
    dsimp only [neg,pos]
    rw [count_occurrences U q w (fun t => f ⊆ t ∧ 0 < w t),
      count_occurrences U q w (fun t => f ⊆ t ∧ w t < 0)]
    push_cast
    rw [Finset.sum_filter,Finset.sum_filter,←Finset.sum_sub_distrib,project_eq_sum]
    apply Finset.sum_congr rfl
    intro t _
    by_cases sub : f ⊆ t
    · rcases le_or_gt 0 (w t) with h|h
      · simp [sub,not_lt.mpr h,abs_of_nonneg h]
        omega
      · simp [sub,h,not_lt.mpr h.le,abs_of_neg h]
    · simp [sub]
  apply Nonempty.intro
  apply Finset.equivOfCardEq
  rw [row] at signed
  change (pos.image some ∪ _).card = neg.card
  by_cases hf : f∈J
  · simp [indicator,hf] at signed
    simp [hf,Finset.card_image_of_injective _ (Option.some_injective _),Finset.card_insert_of_notMem]
    omega
  · simp [indicator,hf] at signed
    simp [hf,Finset.card_image_of_injective _ (Option.some_injective _)]
    omega

end DesignThresholds.Template.Copies
