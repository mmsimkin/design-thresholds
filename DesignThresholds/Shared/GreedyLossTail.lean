module

public import DesignThresholds.Shared.GreedyConcentration
public import DesignThresholds.Shared.GreedyTracking

@[expose] public section

/-! Concentration of actual vertex losses, with stopping and removal. All prefix
events below are evaluated on the same stopped greedy sample. -/
noncomputable section
namespace DesignThresholds.Shared.Greedy

variable {S E V : Type*} [DecidableEq E] [DecidableEq V] (bd : E → Finset V)

def meanLoss (H : Finset E) (v : V) : ℝ := (∑ e ∈ H, loss bd H v e : ℕ) / (H.card : ℝ)

omit [DecidableEq E] in
private theorem mean_eq (H : Finset E) (v : V) :
    ∑ e ∈ H, (loss bd H v e : ℝ) = H.card * meanLoss bd H v := by
  by_cases h : H.Nonempty
  · unfold meanLoss
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h.card_pos.ne'), Nat.cast_sum]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h, meanLoss]

/-- Before stopping, the live-slot degree estimates give a usable uniform bound
on the actual conditional mean. -/
theorem meanLoss_le_live {H : Finset E} (slots : Finset V) (v : V) {d c lo hi : ℕ}
    (hs : slots.Nonempty) (hlo : 0 < lo) (hhi : hi ≤ 3*lo)
    (oneSlot : ∀ e ∈ H, (slots.filter (· ∈ bd e)).card = 1)
    (slotDegrees : ∀ w ∈ slots, lo ≤ (through bd H w).card)
    (here : (through bd H v).card ≤ hi) (uniform : ∀ e ∈ H, (bd e).card = d)
    (codeg : ∀ x y, x ≠ y → (through bd H x ∩ through bd H y).card ≤ c)
    (localDegrees : ∀ f ∈ H, ∀ w ∈ bd f, lo ≤ (through bd H w).card ∧ (through bd H w).card ≤ hi) :
    meanLoss bd H v ≤ 3 * (d-1 : ℕ) * hi / slots.card := by
  have capacity : slots.card*lo ≤ H.card := by
    rw [card_eq_slot_sum bd H slots oneSlot]
    simpa only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] using Finset.sum_le_sum slotDegrees
  have sum_bound := (drift_bounds bd v uniform codeg localDegrees).2
  have size_bound := Nat.mul_le_mul_right ((d-1)*hi) (here.trans hhi)
  have total : (∑ e ∈ H, loss bd H v e) * slots.card ≤ H.card * (3*(d-1)*hi) := by
    calc
      _ ≤ (3*lo*((d-1)*hi))*slots.card := Nat.mul_le_mul_right _ (sum_bound.trans size_bound)
      _ = slots.card*lo*(3*(d-1)*hi) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ capacity
  have Hpos : 0 < (H.card:ℝ) := Nat.cast_pos.mpr ((Nat.mul_pos hs.card_pos hlo).trans_le capacity)
  rw [meanLoss, div_le_div_iff₀ Hpos (Nat.cast_pos.mpr hs.card_pos)]
  exact_mod_cast (by simpa [Nat.mul_comm] using total :
    (∑ e ∈ H, loss bd H v e) * slots.card ≤ 3*(d-1)*hi * H.card)

/-- For each legal pick the tracked flag remembers whether the vertex is still live
and whether the process has continued at every preceding pick. -/
def lossNext (next : S → Finset E → E → S) (running : S → Finset E → Bool) (v : V)
    (st : S × Bool) (H : Finset E) (e : E) : S × Bool :=
  (next st.1 H e, st.2 && running st.1 H && decide (v ∉ bd e))

/-- The removal pick itself has raw loss zero in the manuscript's convention. Its
conditional mean is subtracted on this pick, just as on any other active pick. -/
def lossIncrement (running : S → Finset E → Bool) (v : V) (st : S × Bool) (H : Finset E) (e : E) : ℝ :=
  if st.2 && running st.1 H then (loss bd H v e : ℝ) - meanLoss bd H v else 0

omit [DecidableEq E] in
private theorem centered_loss (H : Finset E) (v : V) :
    ∑ e ∈ H, ((loss bd H v e : ℝ)-meanLoss bd H v) = 0 := by
  rw [Finset.sum_sub_distrib, mean_eq, Finset.sum_const, nsmul_eq_mul, sub_self]

omit [DecidableEq E] in
private theorem centered_square (H : Finset E) (v : V) :
    ∑ e ∈ H, ((loss bd H v e : ℝ)-meanLoss bd H v)^2 ≤ ∑ e ∈ H, (loss bd H v e : ℝ)^2 := by
  let m := meanLoss bd H v
  have eq (e : E) : ((loss bd H v e : ℝ)-m)^2 = (loss bd H v e : ℝ)^2 - 2*m*(loss bd H v e)+m^2 := by ring
  change (∑ e ∈ H, ((loss bd H v e : ℝ)-m)^2) ≤ _
  simp_rw [eq]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mean_eq]
  change _ - 2*m*(H.card*m) + H.card*m^2 ≤ _
  linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) H.card) (sq_nonneg m)]

theorem loss_moments (next : S → Finset E → E → S) (running : S → Finset E → Bool) (v : V)
    (Inv : S → Finset E → Prop) (preserve : ∀ s H, Inv s H → ∀ e ∈ H, Inv (next s H e) (afterPick bd H e))
    {host : Finset E} {d c : ℕ} {M t : ℝ} (hM : 0 ≤ M) (jump : |t| * (d*c : ℕ) ≤ 1)
    (uniform : ∀ e ∈ host, (bd e).card = d)
    (codeg : ∀ x y, x ≠ y → (through bd host x ∩ through bd host y).card ≤ c)
    (mean : ∀ s H, Inv s H → H ⊆ host → running s H = true → meanLoss bd H v ≤ M) :
    MomentConditions bd (lossNext bd next running v) (lossIncrement bd running v)
      (fun st H => Inv st.1 H ∧ H ⊆ host) t ((d*c : ℕ)*M) := by
  have restricted {H : Finset E} (sub : H ⊆ host) (x y : V) (ne : x ≠ y) :
      (through bd H x ∩ through bd H y).card ≤ c :=
    (Finset.card_le_card (Finset.inter_subset_inter (Finset.filter_subset_filter _ sub)
      (Finset.filter_subset_filter _ sub))).trans (codeg x y ne)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro st H h e he
    exact ⟨preserve st.1 H h.1 e he, (Finset.filter_subset _ _).trans h.2⟩
  · intro st H _
    by_cases on : (st.2 && running st.1 H) = true
    · simpa [lossIncrement, on] using centered_loss bd H v
    · simp [lossIncrement, on]
  · intro st H h
    by_cases on : (st.2 && running st.1 H) = true
    · simp only [lossIncrement, on, ite_true]
      apply (centered_square bd H v).trans
      have raw : ∑ e ∈ H, (loss bd H v e : ℝ)^2 ≤ (d*c : ℕ)*∑ e ∈ H, (loss bd H v e : ℝ) := by
        exact_mod_cast second_moment bd v (fun e he => uniform e (h.2 he)) (restricted h.2)
      rw [mean_eq] at raw
      have hmean := mean st.1 H h.1 h.2 (Bool.and_eq_true_iff.mp on).2
      have scaled := mul_le_mul_of_nonneg_left hmean (mul_nonneg (Nat.cast_nonneg (α := ℝ) (d*c))
        (Nat.cast_nonneg H.card))
      linarith only [raw, scaled]
    · simp [lossIncrement, on]; positivity
  · intro st H h e he
    by_cases on : (st.2 && running st.1 H) = true
    · have cap (f : E) (hf : f ∈ H) : (loss bd H v f : ℝ) ≤ (d*c : ℕ) := by
        exact_mod_cast (loss_le bd (H := H) (v := v) (t := f) (restricted h.2)).trans_eq
          (congrArg (·*c) (uniform f (h.2 hf)))
      have total := Finset.sum_le_sum cap
      rw [Finset.sum_const, nsmul_eq_mul, mean_eq] at total
      have pos : 0 < (H.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨e,he⟩)
      have upper := le_of_mul_le_mul_left total pos
      have low : 0 ≤ meanLoss bd H v := by unfold meanLoss; positivity
      have dist : |(loss bd H v e:ℝ)-meanLoss bd H v| ≤ (d*c:ℕ) := abs_le.mpr
        ⟨by linarith only [upper, Nat.cast_nonneg (α := ℝ) (loss bd H v e)], by linarith only [low, cap e he]⟩
      simpa [lossIncrement, on, abs_mul] using (mul_le_mul_of_nonneg_left dist (abs_nonneg t)).trans jump
    · simp [lossIncrement, on]

/-- Marginalizing the final history to its first j picks gives exactly the stopped
j-step law, even if fewer than j choices were available. -/
theorem historyExpect_take (H : Finset E) {j u : ℕ} (hj : j ≤ u) (f : List E → ℝ) :
    historyExpect bd H u (fun l => f (l.take j)) = historyExpect bd H j f := by
  induction u generalizing H j f with
  | zero =>
    have eq : j = 0 := by omega
    subst j
    simp [historyExpect, histories, historyWeight]
  | succ u ih =>
    cases j with
    | zero =>
      unfold historyExpect
      simp only [List.take_zero, ← Finset.sum_mul, sum_historyWeight, one_mul]
      simp [histories, historyWeight]
    | succ j =>
      by_cases live : H.Nonempty
      · rw [historyExpect_succ bd live, historyExpect_succ bd live]
        congr 1
        apply Finset.sum_congr rfl
        intro e he
        exact ih _ (by omega) (fun l => f (e::l))
      · simp [historyExpect, histories, live, historyWeight]

/-- Probability mass of an event evaluated on one stopped history of horizon u. -/
def historyProb (H : Finset E) (u : ℕ) (event : List E → Prop) : ℝ := by
  classical
  exact ∑ l ∈ (histories bd H u).filter event, historyWeight bd H l

private theorem prob_expect (H : Finset E) (u : ℕ) (event : List E → Prop) :
    historyProb bd H u event = historyExpect bd H u (fun l => by classical exact if event l then 1 else 0) := by
  classical
  simp [historyProb, historyExpect, Finset.sum_filter, mul_ite]

theorem historyProb_take (H : Finset E) {j u : ℕ} (hj : j ≤ u) (event : List E → Prop) :
    historyProb bd H u (fun l => event (l.take j)) = historyProb bd H j event := by
  classical
  rw [prob_expect, prob_expect]
  exact historyExpect_take bd H hj (fun l => if event l then 1 else 0)

private theorem historyProb_exists {K : Type*} (H : Finset E) (u : ℕ) (F : Finset K) (A : K → List E → Prop) :
    historyProb bd H u (fun l => ∃ k ∈ F, A k l) ≤ ∑ k ∈ F, historyProb bd H u (A k) := by
  classical
  simp only [historyProb, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro l _
  by_cases any : ∃ k ∈ F, A k l
  · rw [ite_eq_left any]
    obtain ⟨k, hk, hyp⟩ := any
    have h := Finset.single_le_sum (s := F) (f := fun i => if A i l then historyWeight bd H l else 0)
      (fun i _ => by split_ifs <;> simp [historyWeight_nonneg]) hk
    simpa [hyp] using h
  · rw [ite_eq_right any]
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> simp [historyWeight_nonneg]

/-- The centered deviation for one vertex from the start of the run. -/
def trackedSum (next : S → Finset E → E → S) (running : S → Finset E → Bool) (v : V)
    (s : S) (H : Finset E) (l : List E) :=
  cumulative bd (lossNext bd next running v) (lossIncrement bd running v) (s,true) H l

private theorem two_tail (H : Finset E) (u : ℕ) (X : List E → ℝ) (t z A : ℝ)
    (bounds : ∀ r ∈ ({t, -t} : Finset ℝ), historyProb bd H u (fun l => z ≤ r*X l) ≤ A)
    (positive : 0 ≤ A) : historyProb bd H u (fun l => z ≤ |t*X l|) ≤ 2*A := by
  classical
  have eq : (fun l => z ≤ |t*X l|) = (fun l => ∃ r ∈ ({t, -t} : Finset ℝ), z ≤ r*X l) := by
    funext l
    simp [abs_eq_max_neg]
  rw [eq]
  apply (historyProb_exists bd H u {t,-t} (fun r l => z ≤ r*X l)).trans
  apply (Finset.sum_le_sum bounds).trans
  rw [Finset.sum_const, nsmul_eq_mul]
  have card : (({t,-t}:Finset ℝ).card : ℝ) ≤ 2 := by
    by_cases h : t = -t
    · rw [Finset.card_insert_of_mem (Finset.mem_singleton.mpr h), Finset.card_singleton]; norm_num
    · simp [Finset.card_pair h]
  exact mul_le_mul_of_nonneg_right card positive

/-- Simultaneous two-sided bound over vertices and all prefix times of *one* final
history. M bounds the live conditional mean, so the variance parameter per pick is
dcM. Both the removal and the stopping flag are updated on this same path. -/
theorem simultaneous_loss_tail (next : S → Finset E → E → S) (running : S → Finset E → Bool)
    (Inv : S → Finset E → Prop) (preserve : ∀ s H, Inv s H → ∀ e ∈ H, Inv (next s H e) (afterPick bd H e))
    {host : Finset E} {d c : ℕ} {M t : ℝ} (hM : 0 ≤ M) (jump : |t| * (d*c:ℕ) ≤ 1)
    (uniform : ∀ e ∈ host, (bd e).card = d)
    (codeg : ∀ x y, x ≠ y → (through bd host x ∩ through bd host y).card ≤ c)
    (vertices : Finset V)
    (mean : ∀ v ∈ vertices, ∀ s H, Inv s H → H ⊆ host → running s H = true → meanLoss bd H v ≤ M)
    {s : S} (initial : Inv s host) (u : ℕ) (z : ℝ) :
    historyProb bd host u (fun l => ∃ v ∈ vertices, ∃ j ∈ Finset.range (u+1),
      z ≤ |t * trackedSum bd next running v s host (l.take j)|) ≤
      2 * vertices.card * (u+1:ℝ) * Real.exp (u*t^2*((d*c:ℕ)*M)-z) := by
  classical
  let A := Real.exp (u*t^2*((d*c:ℕ)*M)-z)
  have hv : 0 ≤ (d*c:ℕ)*M := mul_nonneg (Nat.cast_nonneg _) hM
  have bound (v : V) (hvertex : v ∈ vertices) (j : ℕ) (hj : j ∈ Finset.range (u+1)) :
      historyProb bd host u (fun l => z ≤ |t * trackedSum bd next running v s host (l.take j)|) ≤ 2*A := by
    have ju := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [historyProb_take bd host ju (fun l => z ≤ |t*trackedSum bd next running v s host l|)]
    apply two_tail bd host j _ t z A _ (Real.exp_pos _).le
    intro r hr
    have same : |r| = |t| := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> simp
    have pow : r^2 = t^2 := by rw [← sq_abs r, same, sq_abs]
    have localBounds := loss_moments bd next running v Inv preserve hM (t := r) (by rw [same]; exact jump)
      uniform codeg (mean v hvertex)
    have tail := history_tail bd hv localBounds (s := (s,true)) (H := host) ⟨initial, Finset.Subset.rfl⟩ j z
    rw [pow] at tail
    apply le_trans _ (tail.trans ?_)
    · unfold historyProb trackedSum
      rfl
    · apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ju) (mul_nonneg (sq_nonneg t) hv)
      linarith only [h]
  apply (historyProb_exists bd host u vertices _).trans
  calc
    _ ≤ ∑ _ ∈ vertices, ∑ _ ∈ Finset.range (u+1), 2*A := by
      apply Finset.sum_le_sum
      intro v hvertex
      exact (historyProb_exists bd host u (Finset.range (u+1)) _).trans (Finset.sum_le_sum (bound v hvertex))
    _ = _ := by simp [nsmul_eq_mul, A]; ring

end DesignThresholds.Shared.Greedy
