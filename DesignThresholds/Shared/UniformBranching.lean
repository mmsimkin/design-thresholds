module

public import DesignThresholds.Shared.GreedyGood
public import DesignThresholds.Shared.GreedyBranch

@[expose] public section

/-! Uniform positive-mass branching for the near-regular greedy matching process. -/
noncomputable section
namespace DesignThresholds.Shared.Greedy

/-- For fixed rank, horizon margin and relative degree accuracy, choose one tolerance
and one size threshold for every host. A set of actual greedy histories of mass at
least one half reaches the horizon and maintains the branching envelope. -/
theorem uniform_branching (d : ℕ) (hd : 0 < d) {γ a : ℝ}
    (hγ : 0 < γ) (ha : 0 < a) (ha1 : a < 1) :
    ∃ ω : ℝ, 0 < ω ∧ ∃ N₀ : ℕ, ∀ {E V : Type*} [DecidableEq E] [DecidableEq V]
      (bd : E → Finset V) (host : Finset E) (vertices U : Finset V)
      (D : ℝ) (c u : ℕ), N₀ ≤ U.card → 0 < D → (u:ℝ) ≤ (1-γ)*U.card →
      vertices.card ≤ d*U.card → U ⊆ vertices → (∀ e ∈ host, bd e ⊆ vertices) →
      (∀ e ∈ host, (U.filter (· ∈ bd e)).card = 1) →
      (∀ e ∈ host, (bd e).card = d) →
      (∀ x y, x ≠ y → (through bd host x ∩ through bd host y).card ≤ c) →
      c * Real.log U.card ≤ ω*D → (∀ v ∈ vertices, |((through bd host v).card:ℝ)-D| ≤ ω*D) →
      ∃ paths : Finset (List E), paths ⊆ histories bd host u ∧
        (∀ l ∈ paths, l.length = u) ∧
        (∀ l ∈ paths, ∀ j < u,
          (a*D)*((U.card-j:ℕ):ℝ)*(((U.card-j:ℕ):ℝ)/U.card)^(d-1) ≤
          (remaining bd host (l.take j)).card) ∧
        1/2 ≤ ∑ l ∈ paths, historyWeight bd host l := by
  classical
  let k := d-1
  let C : ℝ := k*(8+3*(k:ℝ))/γ
  let K : ℝ := 6*k/γ+1
  let b := min (γ^k/2) ((1-a)*γ^k)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hb : 0 < b := lt_min (by positivity) (mul_pos (sub_pos.mpr ha1) (pow_pos hγ _))
  obtain ⟨ρ,hρ,n₁,track⟩ := choose_tracking_accuracy k hb hC
  obtain ⟨τ,hτ,n₂,confidence⟩ := good_loss_mass_uniform d hd hρ hK
  refine ⟨min ρ τ, lt_min hρ hτ, max 1 (max n₁ n₂), ?_⟩
  intro E V _ _ bd host vertices U D c u large hD horizon size slots inside oneSlot uniform codeg scale initial
  have n1 := ((le_max_left n₁ n₂).trans (le_max_right 1 _)).trans large
  have n2 := ((le_max_right n₁ n₂).trans (le_max_right 1 _)).trans large
  have hU : U.Nonempty := Finset.card_pos.mp ((le_max_left 1 _).trans large)
  have hN := Nat.cast_pos (α := ℝ).mpr hU.card_pos
  have hu : u ≤ U.card := by
    apply Nat.cast_le (α := ℝ) |>.mp
    nlinarith only [horizon, mul_nonneg hγ.le hN.le]
  have lossCap := scale.trans (mul_le_mul_of_nonneg_right (min_le_right ρ τ) hD.le)
  let rule := stoppingRule bd host vertices U.card k D u
  let good := goodLoss bd historyNext rule vertices [] host u (ρ*D)
  obtain ⟨_,mass⟩ := confidence U.card n2 D c u hD hu lossCap bd host vertices size uniform codeg
    historyNext rule (historyValid bd host) (fun _ _ h _ he => historyValid_step bd h he)
    (fun v _ _ _ valid _ on => (running_mean_le bd hD hγ horizon slots inside oneSlot uniform codeg
      valid on v).trans (by
        apply div_le_div_of_nonneg_right _ hN.le
        apply mul_le_mul_of_nonneg_right _ hD.le
        dsimp only [K, k]
        linarith)) [] (historyValid_nil bd host)
  let paths := (histories bd host u).filter good
  have capρ := mul_le_mul_of_nonneg_right (min_le_left ρ τ) hD.le
  have tight := track U.card n1 D c hD (Nat.cast_nonneg c) (scale.trans capρ)
  have half : b*D ≤ D*γ^k/2 := calc
    _ ≤ γ^k/2*D := mul_le_mul_of_nonneg_right (min_le_left _ _) hD.le
    _ = _ := by ring
  have pathBranch (l : List E) (hl : l ∈ paths) := by
    obtain ⟨mem,ok⟩ := Finset.mem_filter.mp hl
    exact branch_of_tracking bd ha ha1.le hD hγ horizon (min_le_right _ _) slots oneSlot mem
      (fun j hj => (trajectory_on_good bd hU hD hγ hρ.le (mul_nonneg hρ.le hD.le) horizon
        slots inside oneSlot uniform codeg (fun v hv => (initial v hv).trans capρ)
        mem ok (tight.trans half) j hj).trans tight)
  exact ⟨paths, Finset.filter_subset _ _, fun l hl => (pathBranch l hl).1,
    fun l hl => (pathBranch l hl).2, mass⟩

end DesignThresholds.Shared.Greedy
