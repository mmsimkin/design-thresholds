module

public import DesignThresholds.DependentReadiness

@[expose] public section

/-! Physical pair-codegree tests in the dependent main plus auxiliary sample.
The order cutoff is uniform in both laws and the host. -/
noncomputable section
namespace DesignThresholds.Dependent
open Finset Bulk Bulk.Draw Bulk.Product Filter
open scoped Classical

theorem actual_pairs {A R : ℝ} (rp : 0≤R) (b : ℕ) (size : R<b) :
    ∀ᶠ n : ℕ in atTop,∀ {X E F : Type} [Fintype E] [DecidableEq E] [DecidableEq F] {Al : E→Type} [∀i,Fintype (Al i)]
    {w : X→ℝ} {T : Finset X}, (∀x∈T,0≤w x) → ∀(M : X→Finset E) {p t : ℝ},0≤p → 0≤t → Upper w T M univ p →
    ∀(W : ActionWeights Al), (∀i,W.aux i≤t) → ∀(bd : E→Finset F) (roots : Finset F),
    (∀z∈pairs roots,(p+t)*((univ.filter (fun i=>z.1∈bd i ∧ z.2∈bd i)).card:ℝ)≤A*Real.log n/n) →
    jointMass w T W.law (fun x y=>highPair bd roots (M x) (ActionWeights.auxSample y) b)≤
      (pairs roots).card*(mass w T*(n:ℝ)^(-R)) := by
  filter_upwards [codegree_rate (A:=A) rp b size] with n law
  intro X E F _ _ _ Al _ w T nn M p t pp tp upper W small bd roots cap
  let S (z : F×F) := univ.filter (fun i=>z.1∈bd i ∧ z.2∈bd i)
  have h := law nn W.law M pp tp upper (fun i=>auxTest (A:=Al i)) (fun i=>(aux_mass W i).trans_le (small i))
    (pairs roots) S (fun _ _=>subset_univ _) cap
  apply le_trans _ h
  unfold jointMass
  apply sum_le_sum
  intro x hx
  apply mul_le_mul_of_nonneg_left _ (nn x hx)
  apply prob_le_of_imp
  rintro y ⟨z,hz,large⟩
  refine ⟨z,hz,?_⟩
  simpa only [sampled_aux,S,inter_filter,inter_univ] using large

end DesignThresholds.Dependent
