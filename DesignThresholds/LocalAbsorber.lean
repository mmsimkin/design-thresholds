module

public import DesignThresholds.AbstractTemplateInput

@[expose] public section

/-! A bounded pair of decompositions for an ordinary divisible root. The
quantifier on the ambient size precedes the choice of the old labels. -/
namespace DesignThresholds.Template

/-- The two physical states have the same extra faces, all using a label
outside the old set. The full old-subset restriction is imposed later by grouping. -/
structure TwoStates {n : ℕ} (q r : ℕ) (old : Finset (Fin n))
    (H extra on off : Finset (Finset (Fin n))) : Prop where
  fresh : ∀ f ∈ extra, ¬ f ⊆ old
  uniform : extra ⊆ ordinary n r
  disjoint : Disjoint H extra
  on_blocks : on ⊆ ordinary n q
  off_blocks : off ⊆ ordinary n q
  on_match : Shared.Matching (Finset.powersetCard r) on
  off_match : Shared.Matching (Finset.powersetCard r) off
  on_covers : Shared.covered (Finset.powersetCard r) on = H ∪ extra
  off_covers : Shared.covered (Finset.powersetCard r) off = extra

/-- A single bounded order works for every admissible simple root with at most
h old vertices, also if some of these vertices are isolated. -/
theorem two_states_of_dense {q r B : ℕ} {β : ℝ} (b : 0<B) (pos : 0<β)
    (dp : DenseOrdinaryOmni q r B β) (h : ℕ) :
    ∃ n : ℕ, h≤n ∧ ∀ (old : Finset (Fin n)), old.card≤h →
      ∀ H⊆old.powersetCard r, Robust.OrdinaryDivisible q r n (fun f => if f∈H then 1 else 0) →
      ∃ extra on off, TwoStates q r old H extra on off := by
  classical
  let D := 2^h
  obtain ⟨N,hN⟩ := exists_nat_ge (((r:ℝ)+D)/β)
  let n := max (max r h) (max N (D*B))
  have rh : max r h ≤ n := le_max_left ..
  have rn : r≤n := (le_max_left ..).trans rh
  have right : max N (D*B) ≤ n := le_max_right ..
  have large : ((r:ℝ)+D)/β ≤ (n:ℝ) := hN.trans (by exact_mod_cast (le_trans (le_max_left ..) right : N≤n))
  have floor := (div_le_iff₀ pos).mp large
  have cap : (D:ℝ) ≤ (n:ℝ)/B := (le_div_iff₀ (Nat.cast_pos.mpr b)).mpr (by
    exact_mod_cast (le_trans (le_max_right ..) right : D*B≤n))
  refine ⟨n,(le_max_right ..).trans rh,?_⟩
  intro old oh H ho div
  let removed := old.powersetCard r \ H
  let G := ordinary n r \ removed
  have h_rank : H ⊆ ordinary n r := fun f hf => mem_ordinary.mpr (Finset.mem_powersetCard.mp (ho hf)).2
  have inc : H ⊆ G := fun f hf => Finset.mem_sdiff.mpr ⟨h_rank hf,fun hh => (Finset.mem_sdiff.mp hh).2 hf⟩
  have oldBound : (old.powersetCard r).card ≤ D := by
    have sub : old.powersetCard r ⊆ old.powerset := fun _ hf => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hf).1
    apply (Finset.card_le_card sub).trans
    rw [Finset.card_powerset]
    exact Nat.pow_le_pow_right (by decide) oh
  have sparse (S : Finset (Fin n)) : (degree H S:ℝ) ≤ D := by
    exact_mod_cast (Finset.card_le_card ((Finset.filter_subset ..).trans ho)).trans oldBound
  have dense (S : Finset (Fin n)) (sz : S.card+1=r) : (1-β)*n ≤ (degree G S:ℝ) := by
    have cov : (ordinary n r).filter (S⊆·) ⊆ G.filter (S⊆·) ∪ removed := by
      intro f hf
      by_cases mem : f∈removed
      · exact Finset.mem_union_right _ mem
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
          ⟨(Finset.mem_filter.mp hf).1,mem⟩,(Finset.mem_filter.mp hf).2⟩)
    have lost : degree (ordinary n r) S ≤ degree G S + D :=
      ((Finset.card_le_card cov).trans (Finset.card_union_le ..)).trans
        (Nat.add_le_add_left ((Finset.card_le_card Finset.sdiff_subset).trans oldBound) _)
    change (star (ordinary n r) S).card ≤ _ at lost
    rw [card_ordinary_star S (by omega),show r-S.card=1 by omega,Nat.choose_one_right] at lost
    have cast := (Nat.cast_le (α:=ℝ)).mpr lost
    rw [Nat.cast_sub (by omega),Nat.cast_add] at cast
    have sc : (S.card:ℝ) ≤ r := by exact_mod_cast (show S.card≤r by omega)
    nlinarith only [floor,cast,sc]
  obtain ⟨extra,cands,t,inside,_⟩ := dp n G H D Finset.sdiff_subset inc (Nat.cast_nonneg _) dense (fun S _ => sparse S) cap
  obtain ⟨on,onin,onm,onc⟩ := t.leftovers H (Finset.Subset.refl _) div
  obtain ⟨off,offin,offm,offc⟩ := t.leftovers ∅ (Finset.empty_subset _) (by simp [Robust.OrdinaryDivisible])
  refine ⟨extra,on,off,⟨?_,t.uniform,t.disjoint,onin.trans t.blocks_sub,offin.trans t.blocks_sub,onm,offm,onc,by simpa using offc⟩⟩
  intro f hf sub
  have mem := inside hf
  exact (Finset.mem_sdiff.mp mem).2 (Finset.mem_sdiff.mpr
    ⟨Finset.mem_powersetCard.mpr ⟨sub,mem_ordinary.mp (t.uniform hf)⟩,fun hh => Finset.disjoint_left.mp t.disjoint hh hf⟩)

end DesignThresholds.Template
