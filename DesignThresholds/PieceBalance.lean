module

public import DesignThresholds.ListPartitions

@[expose] public section

/-! Each possible piece is balanced. The block choices contribute a signed
whole boundary, and the pair choices contribute opposite copies of the
same physical face. -/
noncomputable section
namespace DesignThresholds.PartiteList.Choices
open Finset
open scoped Classical
variable {F T A : Type} [Fintype F] [Fintype T] [AddCommGroup A]
variable {rows : T→Finset F} {X : Finset F} (G : Network rows X)

def raw (v : F→A) (a : Atom G) := if positive G a then v a.1 else -v a.1

omit [Fintype F] [Fintype T] in
theorem entry_inj (t : T) (b : Bool) : Function.Injective (entry G t b) :=
  fun _ _ h => Subtype.ext (congrArg Sigma.fst h)

theorem piece_sum_mem (v : F→A) (H : AddSubgroup A) (blocks : ∀ t,∑ f∈rows t,v f∈H)
    (j : Piece G) : ∑ a∈members G j,raw G v a∈H := by
  rcases j with (⟨t,b⟩|⟨f,e⟩)
  · rw [choice_members,sum_image (entry_inj G t b).injOn]
    cases b
    · simpa only [raw,entry,positive,Bool.false_eq_true,if_false,if_true,sum_coe_sort] using blocks t
    · simpa only [raw,entry,positive,if_true,Bool.false_eq_true,if_false,sum_neg_distrib,sum_coe_sort] using H.neg_mem (blocks t)
  · simp [members,raw,negAtom,posAtom,positive]

theorem physical_piece_mem (v : F→A) (H : AddSubgroup A) (blocks : ∀ t,∑ f∈rows t,v f∈H)
    (physical : Atom G→A) (congruent : ∀ a,physical a-raw G v a∈H)
    (j : Piece G) : ∑ a∈members G j,physical a∈H := by
  have h := H.add_mem (H.sum_mem (fun i (_ : i∈members G j) => congruent i)) (piece_sum_mem G v H blocks j)
  simpa only [sum_sub_distrib,sub_add_cancel] using h

end DesignThresholds.PartiteList.Choices
