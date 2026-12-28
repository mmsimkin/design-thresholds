module

public import DesignThresholds.PartitePrecoverTrace

@[expose] public section

/-! Residual support and marked or protected faces along the entire actual
partite precover history. -/
noncomputable section
open scoped Classical
namespace DesignThresholds.Precover.Partite
open Finset Cascade
variable {n q r lam : ℕ} {γ : ℝ} {D : Data q r lam n γ}
namespace Run
variable {x : Transcript q n}

theorem residual_extend {S Y} (fresh : S∉x.past)
    (b : Batch (x.restrictions D) D.O r lam γ (residual (x.restrictions D) D.initial) D.marked S Y)
    (e : Row q n) :
    residual ((x.extend S Y).restrictions D) D.initial e=residual (x.restrictions D) D.initial e-degree Y e := by
  change D.initial e-degree (x.extend S Y).spent e=D.initial e-degree x.spent e-degree Y e
  rw [degree_extend fresh b,Nat.sub_sub]

private theorem side_missed {S Y e} (b :
    Batch (x.restrictions D) D.O r lam γ (residual (x.restrictions D) D.initial) D.marked S Y)
    (rank : e.card=r) (side : ¬S⊆e) (special : e∈D.special) : degree Y e=0 := by
  apply card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
  intro Q hQ
  obtain ⟨inY,inside⟩ := mem_filter.mp hQ
  exact ((x.restrictions D).usable_side (b.allowed Q inY).2.2 inside rank side).2 special

theorem protects (run : Run D x) {e : Row q n} (safe : e∈D.protectedFaces) :
    degree x.spent e=0 := by
  induction run with
  | start => simp [degree]
  | add _ pivot fresh b ih =>
    rw [degree_extend fresh b,ih,zero_add]
    exact side_missed b ((mem_partite.mp (D.protectedRank safe)).1) (D.avoids_protected safe pivot)
      (mem_union_right _ safe)

theorem marks (run : Run D x) {e : Row q n} (marked : e∈D.marked) :
    residual (x.restrictions D) D.initial e=if e∈x.past then 1 else D.initial e := by
  have face := D.damagedRank (D.markedDamaged marked)
  have candidate : e∈D.candidates := mem_union_right _ (D.markedDamaged marked)
  induction run with
  | start => simp [residual,Transcript.restrictions,degree]
  | @add x S Y run pivot fresh b ih =>
    rw [residual_extend fresh b,Transcript.past_extend]
    by_cases eq : S=e
    · subst S
      simpa only [mem_insert_self,ite_true,eq_self,true_and,marked] using b.through e face Subset.rfl
    · have off : ¬S⊆e := fun sub => eq (D.antichain pivot candidate sub)
      rw [side_missed b ((mem_partite.mp face).1) off (mem_union_left _ marked),Nat.sub_zero,ih]
      simp [Ne.symm eq]

theorem live (run : Run D x) {e : Row q n} (pos : residual (x.restrictions D) D.initial e≠0) :
    e∈partite q n r ∧ (Survives (initialHoles (partite q n) D.O r ∪ x.past) e ∨ e∈D.marked ∧ e∈x.past) := by
  induction run with
  | start =>
    have positive : D.initial e≠0 := by simpa [residual,Transcript.restrictions,degree] using pos
    obtain ⟨rank,good⟩ := D.host.supported e positive
    refine ⟨rank,Or.inl ?_⟩
    intro T hT sub
    rcases mem_union.mp hT with hole|early
    · have spec := (mem_filter.mp hole).2
      exact spec.2.2.1 (good T (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq=>spec.1.ne (eq ▸ (mem_partite.mp rank).1)⟩))
    · simp at early
  | @add x S Y run _ fresh b ih =>
    rw [residual_extend fresh b] at pos
    have old : residual (x.restrictions D) D.initial e≠0 := fun z => pos (by rw [z,Nat.zero_sub])
    obtain ⟨rank,prior⟩ := ih old
    refine ⟨rank,?_⟩
    by_cases hit : S⊆e
    · have left := b.through e rank hit
      have both : S=e ∧ S∈D.marked := by by_contra no; exact pos (left.trans (ite_eq_right no))
      obtain ⟨rfl,marked⟩ := both
      exact Or.inr ⟨marked,by simp⟩
    · rcases prior with clean|⟨marked,earlier⟩
      · apply Or.inl
        intro T hT inc
        rcases mem_union.mp hT with hole|proc
        · exact clean T (mem_union_left _ hole) inc
        · rw [Transcript.past_extend] at proc
          rcases mem_insert.mp proc with rfl|older
          · exact hit inc
          · exact clean T (mem_union_right _ older) inc
      · exact Or.inr ⟨marked,by rw [Transcript.past_extend];exact mem_insert_of_mem earlier⟩

/-- A positive face through the new pivot is clean. The only other possible
positive faces contain earlier marked pivots, which form an antichain with S. -/
theorem live_through (run : Run D x) {S : Row q n} (pivot : S∈D.candidates) (fresh : S∉x.past)
    (e : Row q n) (sub : S⊆e) (pos : residual (x.restrictions D) D.initial e≠0) :
    e∈partite q n r ∧ Survives (initialHoles (partite q n) D.O r ∪ x.past) e := by
  obtain ⟨rank,good|⟨_,earlier⟩⟩ := run.live pos
  · exact ⟨rank,good⟩
  · exact (fresh ((D.antichain pivot (run.previous earlier) sub).symm ▸ earlier)).elim

theorem unused_original (run : Run D x) : Disjoint x.spent D.forbidden := by
  induction run with
  | start => simp
  | @add x S Y run _ fresh batch ih =>
    rw [Transcript.spent_extend _ fresh,disjoint_union_left]
    exact ⟨ih,disjoint_left.mpr (fun Q hY h => (batch.allowed Q hY).2.2 (Or.inl h))⟩

/-- Every physical block inspected by a successful packing contains a candidate. -/
theorem spent_has_pivot (run : Run D x) {Q} (hQ : Q∈x.spent) :
    ∃ S∈x.past,S⊆Q := by
  obtain ⟨S,hS,inS⟩ := mem_biUnion.mp hQ
  exact ⟨S,hS,(run.physical_batches S hS).2.1 Q inS⟩

end Run
end DesignThresholds.Precover.Partite
