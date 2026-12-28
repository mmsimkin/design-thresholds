module

public import DesignThresholds.PrecoverTrace

@[expose] public section

/-! Residual support and marked or protected faces along the entire actual
ordinary precover history. -/
noncomputable section
open scoped Classical
namespace DesignThresholds.Precover
open Finset
variable {n q r lam : ℕ} {γ : ℝ} {D : OrdinaryData q r lam n γ}
namespace Run
variable {x : Transcript n}

theorem residual_extend {S Y} (fresh : S∉x.past)
    (b : Batch (x.restrictions D) D.O q r lam γ (residual (x.restrictions D) D.initial) D.marked S Y)
    (e : Finset (Fin n)) :
    residual ((x.extend S Y).restrictions D) D.initial e=residual (x.restrictions D) D.initial e-degree Y e := by
  change D.initial e-degree (x.extend S Y).spent e=D.initial e-degree x.spent e-degree Y e
  rw [degree_extend fresh b,Nat.sub_sub]

private theorem side_missed {S Y e} (b :
    Batch (x.restrictions D) D.O q r lam γ (residual (x.restrictions D) D.initial) D.marked S Y)
    (rank : e.card=r) (side : ¬S⊆e) (special : e∈D.special) : degree Y e=0 := by
  apply card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
  intro Q hQ
  obtain ⟨inY,inside⟩ := mem_filter.mp hQ
  exact ((x.restrictions D).usable_side (b.allowed Q inY).2.2 inside rank side).2 special

theorem protects (run : Run D x) {e : Finset (Fin n)} (safe : e∈D.protectedFaces) :
    degree x.spent e=0 := by
  induction run with
  | start => simp [degree]
  | add _ pivot fresh b ih =>
    rw [degree_extend fresh b,ih,zero_add]
    exact side_missed b (mem_ordinary.mp (D.protectedRank safe)) (D.avoids_protected safe pivot)
      (mem_union_right _ safe)

theorem marks (run : Run D x) {e : Finset (Fin n)} (marked : e∈D.marked) :
    residual (x.restrictions D) D.initial e=if e∈x.past then 1 else D.initial e := by
  have face := D.damagedRank (D.markedDamaged marked)
  have candidate : e∈D.candidates := mem_union_right _ (D.markedDamaged marked)
  induction run with
  | start => simp [residual,Transcript.restrictions,degree]
  | @add x S Y run pivot fresh b ih =>
    rw [residual_extend fresh b,Transcript.past_extend]
    by_cases eq : S=e
    · subst S
      simpa only [mem_insert_self,if_true,eq_self,true_and,marked] using b.through e face Subset.rfl
    · have off : ¬S⊆e := fun sub => eq (D.antichain pivot candidate sub)
      rw [side_missed b (mem_ordinary.mp face) off (mem_union_left _ marked),Nat.sub_zero,ih]
      simp [Ne.symm eq]

theorem live (run : Run D x) {e : Finset (Fin n)} (pos : residual (x.restrictions D) D.initial e≠0) :
    e.card=r ∧ (Clean D.O r x.past e ∨ e∈D.marked ∧ e∈x.past) := by
  induction run with
  | start =>
    have positive : D.initial e≠0 := by simpa [residual,Transcript.restrictions,degree] using pos
    obtain ⟨rank,good⟩ := D.host.supported e positive
    refine ⟨mem_ordinary.mp rank,Or.inl ⟨?_,by simp [Cascade.Survives]⟩⟩
    intro I sub size
    exact good I (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => size.ne (eq ▸ mem_ordinary.mp rank)⟩)
  | @add x S Y run _ fresh b ih =>
    rw [residual_extend fresh b] at pos
    have old : residual (x.restrictions D) D.initial e≠0 := fun z => pos (by rw [z,Nat.zero_sub])
    obtain ⟨rank,prior⟩ := ih old
    refine ⟨rank,?_⟩
    by_cases hit : S⊆e
    · have left := b.through e (mem_ordinary.mpr rank) hit
      have both : S=e ∧ S∈D.marked := by by_contra no; exact pos (left.trans (ite_eq_right no))
      obtain ⟨rfl,marked⟩ := both
      exact Or.inr ⟨marked,by simp⟩
    · rcases prior with clean|⟨marked,earlier⟩
      · refine Or.inl ⟨clean.1,?_⟩
        rw [Transcript.past_extend,Cascade.survives_insert]
        exact ⟨clean.2,hit⟩
      · exact Or.inr ⟨marked,by rw [Transcript.past_extend];exact mem_insert_of_mem earlier⟩

/-- A positive face through the new pivot is clean. The only other possible
positive faces contain earlier marked pivots, which form an antichain with S. -/
theorem live_through (run : Run D x) {S : Finset (Fin n)} (pivot : S∈D.candidates) (fresh : S∉x.past)
    (e : Finset (Fin n)) (sub : S⊆e) (pos : residual (x.restrictions D) D.initial e≠0) :
    e.card=r ∧ Clean D.O r x.past e := by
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
end DesignThresholds.Precover
