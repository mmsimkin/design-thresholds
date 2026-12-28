module

public import DesignThresholds.DynamicPlan

@[expose] public section

/-! Initialization of the same physical state used for every ordinary repair. -/
noncomputable section
namespace DesignThresholds.Template.TopPlacement
open Signed Replacement Filter Finset
open scoped Classical

theorem DynamicPlan.start {q h b n : ℕ} (p : DynamicPlan q h b) (large : p.order≤n)
    (ε : ℝ) (pos : 0<ε) (small : ε≤p.tolerance) (scale : 1≤ε*n)
    (good : Site n→Prop) (base : good ∅) (down : ∀ S, good S → ∀ C⊆S, good C)
    (δ : ℝ) (hδ : δ≤p.tolerance)
    (missing : ∀ C : Site n, C.card<h → good C → ((univ.filter (fun x => x∉C ∧ ¬good (insert x C))).card:ℝ)≤δ*n)
    (X forbidden Y blocks : Finset (Site n)) (abstract : AbstractOrdinary q (h+1) b X Y blocks)
    (dis : Disjoint X forbidden) (legal : ∀ S∈X, ∀ C⊆S, C.card≤h → good C)
    (ridgeX : ∀ C : Site n, C.card=h → (degree X C:ℝ)≤ε*n)
    (ridgeY : ∀ C : Site n, C.card=h → (degree Y C:ℝ)≤b*ε*n)
    (ridgeBlocks : ∀ C : Site n, C.card=h → (degree blocks C:ℝ)≤((b:ℝ)+1)*b*ε*n)
    (avoid : ∀ C : Site n, C.card=h → good C → (degree forbidden C:ℝ)≤δ*n) :
    Nonempty (DynamicState p X Y blocks X forbidden good ε) := by
  classical
  have nL : p.lowerN≤n := (le_max_left ..).trans large
  have nC : p.copyStart≤n := ((le_max_left ..).trans (le_max_right ..)).trans large
  have nA : p.extraStart≤n := ((le_max_right ..).trans (le_max_right ..)).trans large
  obtain ⟨P,W,saved⟩ := p.hierarchy.start n nL good base down δ (hδ.trans p.δle.1) missing
  have physical := p.hierarchy.physical saved
  obtain ⟨empty⟩ := empty_copy_state (q:=q) (h:=h) (w:=p.w) (oldCap:=p.oldCap) (N:=p.copyN) (p.copyCal.large n nC).1
    (fun j => (p.copyPos j).le) pos.le P good
  have ext {C : Site n} (sz:C.card=h) (gd:good C) : (degree forbidden C:ℝ)≤(δ+p.cap h*ε)*n :=
    (avoid C sz gd).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg (p.capPos h).le pos.le)) (Nat.cast_nonneg _))
  obtain ⟨copies,_⟩ := repair_copy_state empty p.one abstract.reserve_rank abstract.uniform abstract.disjoint
    (disjoint_empty_left _) dis ∅ (empty_subset _) (empty_subset _) (by simp) (by simp)
    (fun S hs => p.recipes n nC good P W physical S (mem_ordinary.mp (abstract.uniform (mem_sdiff.mp hs).1)))
    W physical legal p.lowerPos.le (Nat.cast_nonneg b) zero_le_one (p.capPos h).le p.copyCal nC pos (hδ.trans p.δle.2.1)
    (small.trans p.εle.1) scale missing (fun _ => ext) (fun C sz => by simpa only [one_mul] using ridgeX C sz) ridgeY
  let used := eligible blocks (powersetCard (h+1)) X X
  have allUsed : used=blocks := filter_true_of_mem (fun _ _ => inter_subset_right)
  have rank (t) (ht:t∈used) := mem_ordinary.mp (abstract.blocks_sub (allUsed ▸ ht))
  have supported (t) (ht:t∈used) := abstract.supported t (allUsed ▸ ht)
  obtain ⟨absorbers⟩ := initialize_absorber_state copies.system used (union_subset abstract.reserve_rank abstract.uniform)
    rank supported (fun S hs => allUsed.symm ▸ abstract.face_load S hs)
    (fun t ht => p.patterns copies.system t (rank t ht) (supported t ht))
    (p.copyPos h).le (le_refl _) p.extraCal nA pos (hδ.trans p.δle.2.2) (small.trans p.εle.2) scale missing
    (fun C sz gd => by simpa only [zero_mul,add_zero] using avoid C sz gd)
  exact ⟨⟨abstract,Subset.rfl,ridgeX,ridgeY,ridgeBlocks,base,down,P,W,saved,copies,absorbers⟩⟩

/-- Uniform initialization of the ordinary dynamic service. Every constant
and calibration of future repairs is fixed before ε, n and the first host. -/
theorem ordinary_dynamic_service (q h : ℕ) (rq : h+1<q) :
    ∃ b : ℕ, 1≤b ∧ ∃ p : DynamicPlan q h b, ∃ δ₀ : ℝ, 0<δ₀ ∧ δ₀≤p.tolerance ∧
    ∀ ε : ℝ, 0<ε → ε≤δ₀ → ∀ᶠ n : ℕ in atTop, p.order≤n ∧ 1≤ε*n ∧
    ∀ (good : Site n→Prop), good ∅ → (∀ S, good S → ∀ T⊆S, good T) → ∀ δ : ℝ, δ≤δ₀ →
    (∀ T : Site n, T.card<h → good T → ((univ.filter (fun x => x∉T ∧ ¬good (insert x T))).card:ℝ)≤δ*n) →
    ∀ X forbidden : Finset (Site n), X⊆ordinary n (h+1) → Disjoint X forbidden →
    (∀ S∈X, ∀ T⊆S, T.card≤h → good T) →
    (∀ T : Site n, T.card=h → (degree X T:ℝ)≤ε*n) →
    (∀ T : Site n, T.card=h → good T → (degree forbidden T:ℝ)≤δ*n) →
    ∃ Y blocks : Finset (Site n), Nonempty (DynamicState p X Y blocks X forbidden good ε) := by
  obtain ⟨b,hb,δA,ap,dp⟩ := ordinary_abstract_template q (h+1) (by omega) rq
  obtain ⟨plan⟩ := dynamic_plan q h b rq
  refine ⟨b,hb,plan,min δA plan.tolerance,lt_min ap plan.positive,min_le_right ..,?_⟩
  intro ε pos small
  obtain ⟨N,hN⟩ := exists_nat_ge (1/ε)
  filter_upwards [dp ε pos (small.trans (min_le_left ..)), eventually_ge_atTop plan.order,eventually_ge_atTop N] with n select order hn
  have scale : 1≤ε*n := by rw [mul_comm]; exact (div_le_iff₀ pos).mp (hN.trans (by exact_mod_cast hn))
  refine ⟨order,scale,?_⟩
  intro good empty down δ hδ missing X forbidden rank dis legal ridge avoid
  obtain ⟨Y,blocks,abs,ys,bs⟩ := select X rank (fun C sz => ridge C (by omega))
  exact ⟨Y,blocks,plan.start order ε pos (small.trans (min_le_right ..)) scale good empty down δ (hδ.trans (min_le_right ..))
    missing X forbidden Y blocks abs dis legal ridge (fun C sz => ys C (by omega)) (fun C sz => (bs C (by omega)).2) avoid⟩

end DesignThresholds.Template.TopPlacement
