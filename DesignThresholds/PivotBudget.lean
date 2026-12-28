module

public import DesignThresholds.PivotGeometry

@[expose] public section

/-! The complete chronological load budget for a set which remains clean.
Small unions are charged to sparse pivots. Large unions are charged only
while the prior total is below half the budget. -/
noncomputable section
open scoped Classical
namespace DesignThresholds.Precover
open Finset

/-- Test the actual accumulated load of Z at the start of each batch. -/
def budgetChecks {I : Type*} (large : I→Prop) (cost : I→ℝ) (θ : ℝ) : List I → ℝ → Prop
  | [],_ => True
  | i::L,t => (large i → 0<cost i → t<θ) ∧ budgetChecks large cost θ L (t+cost i)

private theorem capped_sum {I : Type*} (L : List I) (large : I→Prop) [DecidablePred large] (cost : I→ℝ) (t h θ b : ℝ)
    (nonneg : ∀ i∈L, 0≤cost i) (step : ∀ i∈L, large i → cost i≤b)
    (below : h≤t) (initial : h≤θ+b) (checks : budgetChecks large cost θ L t) :
    h+(L.map (fun i => if large i then cost i else 0)).sum ≤ θ+b := by
  classical
  induction L generalizing t h with
  | nil => simpa using initial
  | cons i L ih =>
    let amount := if large i then cost i else 0
    have nonnegative := nonneg i (List.mem_cons_self ..)
    have weak : amount≤cost i := by dsimp [amount]; split_ifs <;> simp_all
    have keep : h+amount≤θ+b := by
      by_cases charged : large i
      · rw [show amount=cost i from ite_eq_left charged]
        by_cases pos : 0<cost i
        · exact add_le_add (below.trans (checks.1 charged pos).le) (step i (List.mem_cons_self ..) charged)
        · rwa [show cost i=0 by linarith,add_zero]
      · simpa [amount,charged] using initial
    have tail := ih (t+cost i) (h+amount) (fun j hj => nonneg j (List.mem_cons_of_mem i hj))
      (fun j hj => step j (List.mem_cons_of_mem i hj)) (add_le_add below weak) keep checks.2
    simpa only [List.map_cons,List.sum_cons,←add_assoc] using tail

/-- Every previous batch exhausts at most λ on each r-face. The restriction
on a saturated clean Z and the lower-pivot incidence bound therefore give
the manuscript's load bound at the current prefix. -/
theorem prefix_load {n q r lam : ℕ} (Z : Finset (Fin n)) (L : List (Finset (Fin n)))
    (nodup : L.Nodup) (A : Finset (Fin n)→Finset (Finset (Fin n))) (rq : r≤q)
    (Zrank : Z.card<r) {γ : ℝ} (hγ : 0<γ) (unit : γ≤1)
    (tiny : ((r+1:ℕ):ℝ)*2^r*lam*γ ≤ 1/4) (largeN : max 1 (4*(lam:ℝ))≤γ*n)
    (survives : ∀ S∈L, ¬S⊆Z) (maxRank : ∀ S∈L, S.card≤r)
    (ridge : ∀ R : Finset (Fin n),
      (degree (L.toFinset.filter (fun S => S.card=R.card+1)) R:ℝ)≤γ^(r+1)*n)
    (blocks : ∀ S∈L, A S⊆ordinary n q) (fixed : ∀ S∈L, ∀ t∈A S, S⊆t)
    (cap : ∀ S∈L, ∀ f∈ordinary n r, degree (A S) f≤lam)
    (tests : budgetChecks (fun S => r<(S∪Z).card) (fun S => (degree (A S) Z:ℝ))
      ((γ*n)^(r-Z.card)/2) L 0) :
    (∑ S∈L.toFinset, (degree (A S) Z:ℝ)) ≤ (γ*n)^(r-Z.card) := by
  classical
  let power := r-Z.card
  let M := (γ*n)^power
  have p : 1≤power := by dsimp [power]; omega
  have γn : 1≤γ*n := (le_max_left ..).trans largeN
  have multiplicity : 4*(lam:ℝ)≤M := ((le_max_right ..).trans largeN).trans (le_self_pow₀ γn (by omega : power≠0))
  have light := small_history L.toFinset A Z rq (pow_nonneg hγ.le (r+1))
    (fun S h => survives S (List.mem_toFinset.mp h)) (fun S h => maxRank S (List.mem_toFinset.mp h))
    ridge (fun S h => blocks S (List.mem_toFinset.mp h)) (fun S h => fixed S (List.mem_toFinset.mp h))
    (fun S h => cap S (List.mem_toFinset.mp h))
  have smallCharge : (∑ S∈L.toFinset.filter (fun S => (S∪Z).card≤r), (degree (A S) Z:ℝ)) ≤ M/4 := by
    apply light.trans
    have size : (2:ℝ)^Z.card≤2^r := pow_le_pow_right₀ (by norm_num) Zrank.le
    have extra : γ^(r+1)≤γ^power*γ := by
      rw [←pow_succ]
      exact pow_le_pow_of_le_one hγ.le unit (by dsimp [power]; omega)
    calc
      _ ≤ (r+1:ℕ)*(2:ℝ)^r*(lam*(γ^power*γ))*(n:ℝ)^power := by gcongr
      _ = (((r+1:ℕ):ℝ)*2^r*lam*γ)*M := by dsimp [M]; rw [mul_pow]; ring
      _ ≤ 1/4*M := mul_le_mul_of_nonneg_right tiny (by dsimp [M]; positivity)
      _ = _ := by ring
  have M0 : 0≤M := by dsimp [M]; positivity
  have heavy := capped_sum L (fun S => r<(S∪Z).card) (fun S => (degree (A S) Z:ℝ))
    0 0 (M/2) lam (fun _ _ => Nat.cast_nonneg _) (fun S h more =>
      Nat.cast_le.mpr (large_batch _ (cap S h) S Z (fixed S h) more.le))
    le_rfl (by positivity) tests
  rw [zero_add,←List.sum_toFinset _ nodup] at heavy
  rw [←sum_filter (fun S => r<(S∪Z).card) (fun S => (degree (A S) Z:ℝ))] at heavy
  have split := sum_filter_add_sum_filter_not L.toFinset (fun S => (S∪Z).card≤r) (fun S => (degree (A S) Z:ℝ))
  simp only [not_le] at split
  change _ ≤ M
  linarith

end DesignThresholds.Precover
