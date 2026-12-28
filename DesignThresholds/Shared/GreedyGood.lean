module

public import DesignThresholds.Shared.GreedyStop
public import DesignThresholds.Shared.GreedyBootstrap
public import DesignThresholds.Shared.GreedyPrefix

@[expose] public section

/-! Every good outcome of the actual greedy process tracks the predicted degrees. -/
noncomputable section
namespace DesignThresholds.Shared.Greedy

variable {E V : Type*} [DecidableEq E] [DecidableEq V] (bd : E → Finset V)

theorem length_le_of_mem_histories {H : Finset E} {l : List E} {u : ℕ}
    (h : l ∈ histories bd H u) : l.length ≤ u := by
  induction u generalizing H l with
  | zero =>
    have h' : l = [] := by simpa [histories] using h
    simp [h']
  | succ u ih =>
    by_cases live : H.Nonempty
    · rw [histories, ite_eq_left live] at h
      obtain ⟨e, _, he⟩ := Finset.mem_biUnion.mp h
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
      exact Nat.succ_le_succ (ih ha)
    · have h' : l = [] := by simpa [histories, live] using h
      simp [h']

private theorem mem_live_iff {vertices : Finset V} {l : List E} {v : V} :
    v ∈ liveVertices bd vertices l ↔ v ∈ vertices ∧ ∀ e ∈ l, v ∉ bd e := by
  simp [liveVertices, covered]

/-- Simultaneous control of the actual centered losses gives the deterministic
degree bound at every prefix, including a possible first crossing of the stopping rule. -/
theorem trajectory_on_good {host : Finset E} {vertices U : Finset V} {d c u : ℕ}
    {D γ ρ z : ℝ} {l : List E} (hU : U.Nonempty) (hD : 0 < D) (hγ : 0 < γ)
    (hρ : 0 ≤ ρ) (hz : 0 ≤ z) (hu : (u:ℝ) ≤ (1-γ)*U.card)
    (slots : U ⊆ vertices) (inside : ∀ e ∈ host, bd e ⊆ vertices)
    (oneSlot : ∀ f ∈ host, (U.filter (· ∈ bd f)).card = 1)
    (uniform : ∀ f ∈ host, (bd f).card = d)
    (codeg : ∀ x y, x ≠ y → (through bd host x ∩ through bd host y).card ≤ c)
    (initial : ∀ v ∈ vertices, |((through bd host v).card:ℝ) - D| ≤ ρ*D)
    (path : l ∈ histories bd host u)
    (good : goodLoss bd historyNext (stoppingRule bd host vertices U.card (d-1) D u)
      vertices [] host u z l) :
    let k := d-1
    let C : ℝ := k*(8+3*(k:ℝ))/γ
    let B := ρ*D+z+C*c+(k:ℝ)^2*D/U.card
    B * Real.exp C ≤ D*γ^k/2 →
    ∀ j ≤ l.length, degreeError bd host vertices U.card k D (l.take j) ≤ B*Real.exp C := by
  intro k C B room
  let err (j : ℕ) := degreeError bd host vertices U.card k D (l.take j)
  let target (j : ℕ) := predicted U.card k D j / 2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have limit := length_le_of_mem_histories bd path
  have legalPath := legal_of_mem bd path
  have huN : u ≤ U.card := by
    apply Nat.cast_le (α := ℝ) |>.mp
    calc
      _ ≤ (1-γ)*U.card := hu
      _ ≤ _ := by nlinarith only [mul_nonneg hγ.le (Nat.cast_nonneg (α := ℝ) U.card)]
  apply tracking_until err target hU.card_pos (limit.trans huN) hB hC
  · intro j hj
    exact room.trans (by
      dsimp only [target]
      linarith only [predicted_lower (k := k) hU.card_pos (hj.trans limit) hD.le hγ.le hu])
  intro j hj earlier
  have len (i : ℕ) (hi : i ≤ l.length) : (l.take i).length = i := by simp [hi]
  have on (i : ℕ) (hi : i < j) :
      stoppingRule bd host vertices U.card k D u (l.take i) (remaining bd host (l.take i)) = true := by
    apply decide_eq_true
    rw [len i (hi.le.trans hj)]
    exact ⟨hi.trans_le (hj.trans limit), earlier i hi⟩
  have err0 (i : ℕ) : 0 ≤ err i := degreeError_nonneg bd _ _ _ _ _ _
  apply degreeError_le bd (add_nonneg hB (mul_nonneg (div_nonneg hC (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun i _ => err0 i)))
  intro v hv
  obtain ⟨inSet,survives⟩ := (mem_live_iff bd).mp hv
  have center := goodLoss_centered bd _ good inSet (hj.trans limit) hj survives on
  let μ (i : ℕ) := meanLoss bd (remaining bd host (l.take i)) v
  have drift (i : ℕ) (hi : i < j) :
      |μ i - k*predicted U.card k D i/((U.card:ℝ)-i)| ≤ C/U.card*(err i+c) := by
    have hvi := (mem_live_iff bd).mpr
      ⟨inSet, fun e he => survives e (List.take_subset_take_left l hi.le he)⟩
    have valid : historyValid bd host (l.take i) (remaining bd host (l.take i)) :=
      ⟨legal_take bd legalPath i, rfl⟩
    simpa only [len i (hi.le.trans hj)] using
      running_drift bd hD hγ hu slots inside oneSlot uniform codeg valid (on i hi) hvi
  rw [len j hj]
  exact trajectory_error hU.card_pos ((hj.trans limit).trans huN) hD.le hC (Nat.cast_nonneg c)
    μ err (initial v inSet) center drift

end DesignThresholds.Shared.Greedy
