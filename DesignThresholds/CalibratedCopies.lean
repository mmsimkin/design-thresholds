module

public import DesignThresholds.InstalledCopies

@[expose] public section

/-! Install every signed copy once. Both source and output estimates are
on the same physical labels, with constants chosen before the filling. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset PartiteLift Replacement Choices
open scoped Classical
variable {q n h : ℕ} {T : Type} [Fintype T]
variable {rows : T→Finset (Physical q n)} {X : Finset (Physical q n)} (G : Network rows X)

theorem prepare_copies (rootRank : ∀ a : Atom G,a.1∈partite q n (h+1))
    {n₀ : ℕ} {B : ℕ→ℝ} {ξ δ₀ ε₀ : ℝ}
    (cal : PlacementCalibration (h+1) (copyWidth q (h+1)*2^(h+1)) (2*(h+1)+q*(2^q+1)) (copyWidth q (h+1))
      (copySource q (h+1)) 1 B δ₀ ε₀ n₀)
    (rq : h+1<q) (hn : n₀≤n) (ep : 0<ξ) (small : ξ≤ε₀) (scale : 1≤ξ*n)
    (source : ∀ C : Physical q n,C.card≤h → ((univ.filter (fun a : Atom G => C⊆a.1)).card:ℝ)*copyWidth q (h+1)≤
      copySource q (h+1)*ξ*(n:ℝ)^(h+1-C.card))
    (guests : ∀ C : Physical q n,C.card≤h → (degree X C:ℝ)≤ξ*(n:ℝ)^(h+1-C.card)) :
    ∃ z : PlacedCopies G (h+1),∀ C : Physical q n,C.card≤h →
      (degree z.base C:ℝ)≤B C.card*ξ*(n:ℝ)^(h+1-C.card) := by
  let A := privateAtoms G
  obtain ⟨J,work,sep,loads⟩ := static_copy_batch A Sigma.fst (fun a _ => rootRank a) (positive G) X cal rq hn ep small zero_le_one scale
    (fun C hc => by
      have rank := (mem_partite.mp hc).1
      simpa only [rank,Nat.add_sub_cancel_left,pow_one,one_mul] using guests C rank.le)
    (fun C small => by
      have sub : A.filter (fun a => C⊆a.1)⊆univ.filter (fun a : Atom G => C⊆a.1) := fun a ha => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) (Nat.cast_nonneg _)).trans (source C small))
  let z := installed G rootRank J work sep
  refine ⟨z,?_⟩
  have base : z.base=A.biUnion J := by
    apply biUnion_congr rfl
    intro a ha
    have old : actual G a=false := (mem_filter.mp ha).2
    simp only [z,installed,old,Bool.false_eq_true,if_false]
  rw [base];exact loads

end DesignThresholds.PartiteList
