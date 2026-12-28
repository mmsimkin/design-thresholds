module

public import DesignThresholds.AbsorberRepair

@[expose] public section

/-! Joint physical placement of all ordinary copies and additional absorbers. -/
noncomputable section
namespace DesignThresholds.Template.TopPlacement
open Replacement Signed Filter

/-- All sparse physical families before the two-state transport. The
degree ceilings precede the allowance for extra forbidden faces. -/
theorem sparse_ordinary_absorber_stage (q h : ℕ) (rq : h+1<q) :
    ∃ b w a : ℕ, 1≤b ∧ ∃ B C : ℕ→ℝ, (∀ j, 0<B j) ∧ (∀ j, 0<C j) ∧ ∃ δ₀ : ℝ, 0<δ₀ ∧
    ∀ F : ℝ, 0≤F → ∃ ε₀ : ℝ, 0<ε₀ ∧ ∀ ε : ℝ, 0<ε → ε≤ε₀ →
    ∀ᶠ n : ℕ in atTop, ∀ (good : Site n→Prop) [DecidablePred good], good ∅ →
    (∀ S, good S → ∀ T⊆S, good T) → ∀ δ : ℝ, δ≤δ₀ →
    (∀ T : Site n, T.card<h → good T →
      ((Finset.univ.filter (fun x => x∉T ∧ ¬good (insert x T))).card:ℝ)≤δ*n) →
    ∀ X forbidden : Finset (Site n), X⊆ordinary n (h+1) → Disjoint X forbidden →
    (∀ S∈X, ∀ T⊆S, T.card≤h → good T) →
    (∀ T : Site n, T.card=h → (degree X T:ℝ)≤ε*n) →
    (∀ T : Site n, T.card=h → good T → (degree forbidden T:ℝ)≤(δ+F*ε)*n) →
    ∃ (Y blocks : Finset (Site n)) (P row : Site n→Weights (Fin n)) (J extra off on : Site n→Finset (Site n)),
      AbstractOrdinary q (h+1) b X Y blocks ∧
      (∀ T : Site n, T.card=h → (degree Y T:ℝ)≤b*ε*n ∧ (degree blocks T:ℝ)≤((b:ℝ)+1)*b*ε*n) ∧
      CopySystem q h w X Y forbidden good P J row B ε ∧ Installed q h a (X∪Y) blocks forbidden J good extra off on C ε := by
  obtain ⟨b,w,one,B,hB,δC,dc,copies⟩ := sparse_ordinary_copy_stage q h rq
  obtain ⟨a,N,patterns⟩ := copy_absorber_patterns q h w rq
  have pos := (hB h).le
  obtain ⟨C,δA,da,εbase,_,n₀,pre⟩ := choose_placement_constants (h+1) (a*2^(h+1))
    ((q.choose (h+1)*w)*(h+1)+N) a (B h+B h*b*a) 0 (by positivity) (le_refl _)
  refine ⟨b,w,a,one,B,C,hB,pre.positive,min δC δA,lt_min dc da,?_⟩
  intro F hF
  obtain ⟨εC,ec,copyStage⟩ := copies F hF
  obtain ⟨εA,ea,cal⟩ := pre.extra_forbidden F hF
  refine ⟨min εC εA,lt_min ec ea,?_⟩
  intro ε hε small
  obtain ⟨N₀,hN⟩ := exists_nat_ge (1/ε)
  filter_upwards [copyStage ε hε (small.trans (min_le_left ..)),eventually_ge_atTop n₀,eventually_ge_atTop N₀]
    with n bound large enough
  intro good _ empty down δ hδ missing X forbidden rank dis legal ridge avoid
  obtain ⟨Y,blocks,P,row,J,abs,loads,sys⟩ := bound good empty down δ (hδ.trans (min_le_left ..)) missing X forbidden rank dis legal ridge avoid
  have size (t) (ht:t∈blocks) := mem_ordinary.mp (abs.blocks_sub ht)
  have cs (t) (ht:t∈blocks) := patterns sys (le_refl _) t (size t ht) (abs.supported t ht)
  have scale : 1≤ε*n := by
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp (hN.trans (by exact_mod_cast enough))
  obtain ⟨state⟩ := initialize_absorber_state sys blocks (Finset.union_subset rank abs.uniform) size abs.supported
    abs.face_load cs pos hF cal large hε (hδ.trans (min_le_right ..)) (small.trans (min_le_right ..)) scale missing avoid
  exact ⟨Y,blocks,P,row,J,state.extra,state.off,state.on,abs,loads,sys,state.installed⟩

end DesignThresholds.Template.TopPlacement
