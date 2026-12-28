module

public import DesignThresholds.PartiteClosingDamage

@[expose] public section

/-! In rank one the empty ridge is the only possible closure record. A
single hypothetical damage observation would contradict Lemma 10 on a
good common sample, provided the actual retirement count is affordable. -/
noncomputable section
namespace DesignThresholds.ReservePattern.PartiteDamage
open Finset Cascade
open scoped Classical
variable {q n : ℕ}

theorem rank_one_closed (D : PartiteDamage q 0 n) (T : Finset (Finset (Fin q × Fin n)))
    (over : Finset (Fin q × Fin n)→Prop) {κ χ η ζ ξ : ℝ}
    (kn : 0≤κ) (xp : ξ≤1) (ret : (T.card:ℝ)≤χ*n) (defect : (D.defects.card:ℝ)≤ζ*n)
    (safe : ¬over ∅) (sample : ¬partiteDamageFailure q 0 n κ η χ ζ ξ D.ρ D.H) :
    (D.rule T over κ χ η).closed ∅ := by
  have guard (S : Finset (Fin q × Fin n)) (sz : S.card=0) : (degree T S:ℝ)≤χ*n := by
    obtain rfl := card_eq_zero.mp sz
    simpa only [degree,empty_subset,filter_true] using ret
  have damaged : (degree (D.damaged ∅ T) ∅:ℝ)≤η*n := by
    by_contra! high
    let obs : D.Observation κ χ η :=
      ⟨∅,∅,T,card_empty,by simp [Survives],fun S sz _=>guard S sz,high.le⟩
    have few := D.few_ridges [obs] ∅ (by simp) (by simp [obs]) (by simp)
      (fun S sz=>by obtain rfl := card_eq_zero.mp sz;simpa only [degree,empty_subset,filter_true] using defect)
      (fun S=>by simp [extensionLoad];positivity) sample
    have one : (1:ℝ)<ξ := by simpa [obs] using few
    exact (not_lt_of_ge xp) one
  intro j S hit
  obtain ⟨rank,_,reason⟩ := hit
  obtain rfl := card_eq_zero.mp (Nat.eq_zero_of_le_zero rank)
  rcases reason with ⟨_,small,_⟩|⟨_,_,high⟩|⟨_,heavy⟩|⟨_,_,high⟩
  · omega
  · exact (not_lt_of_ge (guard ∅ card_empty)) high
  · exact safe heavy
  · exact (not_lt_of_ge damaged) high

theorem rank_one_initial {O : Set (Finset (Fin q × Fin n))} (empty : ∅∈O) :
    initialHoles (partite q n) O 1=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro S hs
  obtain ⟨_,rank,_,bad,_⟩ := mem_filter.mp hs
  exact bad ((card_eq_zero.mp (by omega : S.card=0)).symm ▸ empty)

end DesignThresholds.ReservePattern.PartiteDamage
