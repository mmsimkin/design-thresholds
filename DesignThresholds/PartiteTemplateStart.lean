module

public import DesignThresholds.PartiteCurrent
public import DesignThresholds.PartiteInitialState
public import DesignThresholds.PartiteClosureRepair

@[expose] public section

/-! Specialize a partite static template to the original reserve and place
all dynamic records before the first closure. -/
noncomputable section
namespace DesignThresholds.PartiteLift
open Finset Filter Shared Cascade ReservePattern Bulk.Partite
open scoped Classical

def StaticInput (q h mult : ℕ) : Prop :=
  ∀ η : ℝ,0<η → ∃ ε : ℝ,0<ε ∧ ∀ᶠ n : ℕ in atTop,
    ∀ X : Finset (Physical q n),X⊆partite q n (h+1) →
      (∀S∈partite q n h,(degree X S:ℝ)≤ε*n) →
      ∃ A P : Finset (Physical q n),A∪X⊆partite q n (h+1) ∧ Disjoint A X ∧
      (∀S∈partite q n h,(degree A S:ℝ)≤η*n) ∧ (∀S∈partite q n h,(degree P S:ℝ)≤η*n) ∧
      P⊆partite q n q ∧ (∀Q∈P,Q.powersetCard (h+1)⊆A∪X) ∧
      (∀ f∈partite q n (h+1),degree P f≤ mult) ∧
      ∀ L⊆X,Robust.Balanced q (h+1) n (fun f=>if f∈L then 1 else 0) →
        ∃ Y⊆P,RefinedAbsorption.IsDecomposition q (h+1) (A∪L) Y

variable {q h mult : ℕ} {ε : ℝ} (p : PlacementPlan q h mult)

/-- The input reserve density may be smaller than the dynamic load budget
by a factor selected by the static template theorem. -/
theorem template_start (static : StaticInput q h mult) (rq : h+1<q) (ep : 0<ε) (es : ε≤p.ε) :
    ∃ θ > (0:ℝ), θ≤ε ∧ ∀ᶠ n : ℕ in atTop, p.N≤n ∧ 1≤ε*n ∧
      ∀ (D : PartiteDamage q h n) {lam : ℕ} {O : Set (Physical q n)} {m : Physical q n→ℕ}
        {Z mask : Finset (Physical q n)} {ζ μ : ℝ},
      Robust.Instance (partite q n) (Robust.partClasses q n) q (h+1) lam n ζ O m Z →
      D.H⊆partite q n (h+1) → D.defects=Robust.defects O (partite q n (h+1)) m lam →
      0≤μ → 2*q*μ+ζ≤p.δ →
      (∀I∈partite q n h,(degree mask I:ℝ)≤2*q*μ*n ∧ (degree (D.H∩full (h+1) O m lam) I:ℝ)≤θ*n) →
      let R := initialHoles (partite q n) O (h+1)
      let orig := D.remaining R ∅
      ∃ Y blocks : Finset (Physical q n),
        Nonempty (LocalState p orig Y blocks orig (mask∪D.defects) (PartiteDamage.terminalGood (h+1) R) ε) ∧
        ∀ L⊆orig,Flat.admissible q (h+1) n L →
          ∃chosen⊆blocks,Matching (powersetCard (h+1)) chosen ∧ covered (powersetCard (h+1)) chosen=L∪Y := by
  obtain ⟨allow,ap,ready⟩ := static ε ep
  refine ⟨min allow ε,lt_min ap ep,min_le_right ..,?_⟩
  filter_upwards [ready,eventually_ge_atTop p.N,tendsto_natCast_atTop_atTop.eventually_ge_atTop (1/ε)] with n step large bound
  have scale : 1≤ε*n := ((div_le_iff₀ ep).mp bound).trans_eq (mul_comm ..)
  refine ⟨large,scale,?_⟩
  intro D lam O m Z mask ζ μ host rank defects mp room ridges
  let R := initialHoles (partite q n) O (h+1)
  let X := D.remaining R ∅
  have fullX : X=D.H∩full (h+1) O m lam := PartiteDamage.initial_remaining host rank defects
  have sub : X⊆partite q n (h+1) := fullX ▸ inter_subset_left.trans rank
  have limit (I) (hi : I∈partite q n h) : (degree X I:ℝ)≤ min allow ε*n := fullX ▸ (ridges I hi).2
  obtain ⟨Y,blocks,both,apart,ay,bp,legal,support,sharing,serve⟩ := step X sub
    (fun I hi=>(limit I hi).trans (mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg n)))
  have geo : StaticGeometry q h n mult X Y blocks ε :=
    ⟨sub,subset_union_left.trans both,legal,apart.symm,fun Q hQ=>by simpa only [union_comm] using support Q hQ,
      fun I hi=>(limit I hi).trans (mul_le_mul_of_nonneg_right (min_le_right ..) (Nat.cast_nonneg n)),ay,bp,sharing⟩
  have nonneg : 0≤2*q*μ := mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg q)) mp
  have host' := PartiteDamage.initial_lowerHost host (show ζ≤p.δ by linarith only [nonneg,room])
  have good (S) (hs : S∈X) : Robust.GoodFace (PartiteDamage.terminalGood (h+1) R) S := by
    rw [PartiteDamage.initial_good host]
    exact (mem_filter.mp (mem_inter.mp (fullX ▸ hs)).2).2.1
  have fee (C) (hc : C∈PartiteDamage.terminalGood (h+1) R) (sz : C.card=h) :
      (degree (mask∪D.defects) C:ℝ)≤p.δ*n := by
    have legalC := sz ▸ hc.2.1
    have fx : (degree (mask∪D.defects) C:ℝ)≤degree mask C+degree D.defects C := by
      unfold degree;rw [filter_union];exact_mod_cast card_union_le ..
    rw [defects] at fx ⊢
    exact fx.trans ((add_le_add (ridges C legalC).1 (host.sparse C legalC)).trans (by
      rw [←add_mul];exact mul_le_mul_of_nonneg_right room (Nat.cast_nonneg n)))
  refine ⟨Y,blocks,p.start X Y blocks _ _ geo rq large ep scale le_rfl es host' good fee,?_⟩
  intro L inc balanced
  obtain ⟨chosen,incl,dec⟩ := serve L inc balanced
  obtain ⟨packing,cover⟩ := Template.decomp_matching dec
  exact ⟨chosen,incl,packing,cover.trans (union_comm ..)⟩

end DesignThresholds.PartiteLift
