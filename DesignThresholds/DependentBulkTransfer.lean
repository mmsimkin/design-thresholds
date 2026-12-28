module

public import DesignThresholds.DependentReadiness
public import DesignThresholds.PivotSample

@[expose] public section

/-! Forget the independent categorical labels and retain the actual
Bernoulli auxiliary sample on the entire physical host. -/
noncomputable section
namespace DesignThresholds.Dependent
open Finset Bulk Bulk.Product
open scoped Classical
variable {X E V : Type*} [Fintype E] [DecidableEq E] [DecidableEq V]
variable {Al : E→Type*} [∀i,Fintype (Al i)]

theorem aux_events (W : ActionWeights Al) {t : ℝ} (rate : ∀i,W.aux i=t) (event : Finset E→Prop) :
    Product.prob W.law (fun y=>event (ActionWeights.auxSample y))=Bernoulli.prob univ t event := by
  rw [W.physical_events (fun _=>event)]
  rw [sum_comm]
  simp only [Bernoulli.prob,sum_filter,powerset_univ]
  apply sum_congr rfl
  intro A _
  by_cases good : event A
  · simp only [good,if_true,←sum_mul]
    have total := VariableBernoulli.sum_weight (univ : Finset E) W.main
    simp only [powerset_univ] at total
    rw [total,one_mul]
    simp [VariableBernoulli.weight,Bernoulli.weight,rate]
  · simp [good]

theorem physical_bound {w : X→ℝ} {U : Finset X} (nn : ∀x∈U,0≤w x) (W : ActionWeights Al)
    {t : ℝ} (tp : 0≤t) (ts : t≤1) (rate : ∀i,W.aux i=t) (row : E ↪ V) (Q : Finset V) (inside : univ.map row⊆Q)
    (success : X→Finset V→Prop) (up : ∀x∈U,∀H K,H⊆K → success x H → success x K)
    (ready : X→(∀i,Outcome (Al i))→Prop) (pack : ∀x∈U,∀y,ready x y → success x ((ActionWeights.auxSample y).map row)) :
    (∑x∈U,w x*Bernoulli.prob Q t (fun H=>¬success x H))≤jointMass w U W.law (fun x y=>¬ready x y) := by
  unfold jointMass
  apply sum_le_sum
  intro x hx
  apply mul_le_mul_of_nonneg_left _ (nn x hx)
  apply (Bernoulli.prob_mono_event tp ts (fun H _ no h=>no (up x hx _ _ inter_subset_left h))).trans
  rw [Bernoulli.prob_inter Q _ inside t (fun H=>¬success x H),Bernoulli.prob_map,←aux_events W rate]
  apply prob_le_of_imp
  exact fun y bad ok=>bad (pack x hx y ok)

theorem vanishing_cost {c η a : ℝ} (ep : 0<η) : ∀ᶠ n : ℕ in Filter.atTop,∀ L : ℝ,0≤L →
    L*c*(n:ℝ)^(-(a+1))≤L*η*(n:ℝ)^(-a) := by
  obtain ⟨N,big⟩ := exists_nat_ge (c/η)
  filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n bound
  intro L nn
  have pos : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have paid : c≤η*n := by
    rw [mul_comm η _,←div_le_iff₀ ep]
    exact big.trans (Nat.cast_le.mpr ((le_max_left ..).trans bound))
  rw [show -(a+1)= -1+-a by ring,Real.rpow_add pos,Real.rpow_neg_one]
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg pos.le _)
  rw [←div_eq_mul_inv,div_le_iff₀ pos,mul_assoc]
  exact mul_le_mul_of_nonneg_left paid nn

end DesignThresholds.Dependent
