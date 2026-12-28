module

public import DesignThresholds.Shared.GreedyConfidence

@[expose] public section

/-! Centered greedy losses on surviving vertices along an active history prefix. -/
noncomputable section
namespace DesignThresholds.Shared.Greedy

variable {E V : Type*} [DecidableEq V] (bd : E → Finset V)

/-- As long as the run is active and the vertex survives, the tracked centered sum
equals the net degree drop minus the sum of the conditional means. -/
theorem trackedSum_eq_degree_drop (running : List E → Finset E → Bool) (v : V)
    (s : List E) (H : Finset E) (l : List E) (live : ∀ e ∈ l, v ∉ bd e)
    (active : ∀ j < l.length, running (s ++ l.take j) (remaining bd H (l.take j)) = true) :
    trackedSum bd (fun s _ e => s ++ [e]) running v s H l =
      (through bd H v).card - ((through bd (remaining bd H l) v).card : ℝ) -
        ∑ j ∈ Finset.range l.length, meanLoss bd (remaining bd H (l.take j)) v := by
  induction l generalizing s H with
  | nil => simp [trackedSum, cumulative, remaining]
  | cons e l ih =>
    have he := live e List.mem_cons_self
    have now : running s H = true := by
      simpa [remaining] using active 0 (by simp)
    have rest := ih (s ++ [e]) (afterPick bd H e)
      (fun f hf => live f (List.mem_cons_of_mem _ hf))
      (fun j hj => by simpa [remaining, List.append_assoc] using active (j+1) (by simpa using hj))
    have step : trackedSum bd (fun s _ e => s ++ [e]) running v s H (e::l) =
        (loss bd H v e : ℝ) - meanLoss bd H v +
          trackedSum bd (fun s _ e => s ++ [e]) running v (s ++ [e]) (afterPick bd H e) l := by
      simp [trackedSum, cumulative, lossNext, lossIncrement, he, now]
    have drop : (loss bd H v e : ℝ) + (through bd (afterPick bd H e) v).card =
        (through bd H v).card := by exact_mod_cast loss_add_surviving bd he
    rw [step, rest, List.length_cons, Finset.sum_range_succ']
    simp only [List.take_succ_cons, List.take_zero, remaining]
    linarith only [drop]

/-- A good history provides the centered-error hypothesis of `trajectory_error`
at each prefix whose previous steps were active and whose vertex is still live. -/
theorem goodLoss_centered (running : List E → Finset E → Bool) {vertices : Finset V}
    {host : Finset E} {u j : ℕ} {z : ℝ} {l : List E}
    (good : goodLoss bd (fun s _ e => s ++ [e]) running vertices [] host u z l)
    {v : V} (hv : v ∈ vertices) (hju : j ≤ u) (hjl : j ≤ l.length)
    (live : ∀ e ∈ l.take j, v ∉ bd e)
    (active : ∀ i < j, running (l.take i) (remaining bd host (l.take i)) = true) :
    |((through bd host v).card : ℝ) - (through bd (remaining bd host (l.take j)) v).card -
      ∑ i ∈ Finset.range j, meanLoss bd (remaining bd host (l.take i)) v| ≤ z := by
  have len : (l.take j).length = j := by simp [hjl]
  have a : ∀ i < (l.take j).length,
      running ([] ++ (l.take j).take i) (remaining bd host ((l.take j).take i)) = true := by
    intro i hi
    rw [len] at hi
    simpa [List.take_take, Nat.min_eq_left hi.le] using active i hi
  have h := good v hv j hju
  rw [trackedSum_eq_degree_drop bd running v [] host (l.take j) live a, len] at h
  have sumEq : ∑ i ∈ Finset.range j, meanLoss bd (remaining bd host ((l.take j).take i)) v =
      ∑ i ∈ Finset.range j, meanLoss bd (remaining bd host (l.take i)) v := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [List.take_take, Nat.min_eq_left (Finset.mem_range.mp hi).le]
  exact (sumEq ▸ h).le

end DesignThresholds.Shared.Greedy
