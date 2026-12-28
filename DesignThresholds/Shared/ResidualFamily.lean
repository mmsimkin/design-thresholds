module

public import DesignThresholds.Shared.SelectionBounds

@[expose] public section

/-! Physical output of the shared-residual construction (Lemma 6). -/

namespace DesignThresholds.Shared

variable {E V : Type*} [DecidableEq E] [DecidableEq V]

/-- All packings cover the same set `J`. Every subset of any one packing can be
activated together with `K`. The near-full support guarantee holds simultaneously
for all nonempty subfamilies whose log loss is within the tolerance `t*N`. -/
structure ResidualFamily (bd : E → Finset V) (host retained : Finset E) (Z : Finset V)
    (d N : ℕ) (D η t : ℝ) where
  K : Finset V
  J : Finset V
  family : Finset (Finset E)
  m : ℕ
  live : family.Nonempty
  small : (K.card : ℝ) ≤ η*N
  large : (1-η)*N ≤ (m : ℝ)
  avoids : Disjoint K Z ∧ Disjoint J (K ∪ Z)
  physical : Pruning.support family ⊆ host
  geometry : ∀ P ∈ family, Matching bd P ∧ P.card = m ∧ covered bd P = J
  activate : ∀ P ∈ family, Activates bd retained P K
  entropy : m*(Real.log D-d+1) - η*N ≤ Real.log family.card
  support : ∀ B ⊆ family, B.Nonempty → Real.log ((family.card : ℝ)/B.card) ≤ t*N →
    ((host \ Pruning.support B).card : ℝ) ≤ η*N*D

/-- Project the bounded selection to its physical packings, common residual and covered set. -/
def ResidualFamily.of_selection {I : Type*} [DecidableEq I] {F : Restriction.Input E I}
    {bd : E → Finset V} {J Z : Finset V} {d N : ℕ} {Λ z D η t : ℝ} {host retained : Finset E}
    (s : Restriction.Input.Selection F bd J d Λ z retained) (bounds : s.Bounds host N D η t)
    (avoid : Disjoint J Z) (hosted : ∀ M ∈ F.original, M ⊆ host) :
    ResidualFamily bd host retained Z d N D η t where
  K := s.K
  J := J \ (s.K ∪ covered bd s.Q)
  family := s.packings
  m := F.slots.card - s.L.card
  live := s.live
  small := bounds.residual_small
  large := by
    obtain ⟨P, hp⟩ := s.live
    have heq : P.card = F.slots.card - s.L.card := by have := (s.geometry P hp).2.1; omega
    simpa only [← heq] using bounds.packing_large P hp
  avoids := ⟨avoid.mono_left s.residual, Finset.disjoint_union_right.mpr ⟨
    Finset.disjoint_left.mpr (fun _ h hK => (Finset.mem_sdiff.mp h).2 (Finset.mem_union_left _ hK)),
    avoid.mono_left Finset.sdiff_subset⟩⟩
  physical := by
    intro e he
    obtain ⟨P, hp, he⟩ := Finset.mem_biUnion.mp he
    obtain ⟨M, hm, inc⟩ := s.original_word P hp
    exact hosted M hm (inc (Finset.mem_union_right _ he))
  geometry := by
    intro P hp
    obtain ⟨_, size, matching, _, _, cover, _⟩ := s.geometry P hp
    exact ⟨matching, by omega, cover⟩
  activate := fun P hp => (s.geometry P hp).2.2.2.2.2.2
  entropy := bounds.entropy
  support := bounds.support

end DesignThresholds.Shared
