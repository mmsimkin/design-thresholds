module

public import DesignThresholds.Shared.GreedyGeometry
public import DesignThresholds.Shared.GreedyTrajectory
public import DesignThresholds.Shared.GreedyLossTail

@[expose] public section

/-! Stopping and conditional drift for the actual chronological greedy history in §5. -/
noncomputable section
namespace DesignThresholds.Shared.Greedy

variable {E V : Type*} [DecidableEq E] [DecidableEq V] (bd : E → Finset V)

def degreeError (host : Finset E) (vertices : Finset V) (N k : ℕ) (D : ℝ) (l : List E) : ℝ :=
  let live := liveVertices bd vertices l
  if h : live.Nonempty then live.sup' h fun v =>
    |((through bd (remaining bd host l) v).card:ℝ) - predicted N k D l.length| else 0

theorem le_degreeError {host : Finset E} {vertices : Finset V} {N k : ℕ} {D : ℝ} {l : List E}
    {v : V} (hv : v ∈ liveVertices bd vertices l) :
    |((through bd (remaining bd host l) v).card:ℝ)-predicted N k D l.length| ≤
      degreeError bd host vertices N k D l := by
  simp only [degreeError, dite_eq_left (show (liveVertices bd vertices l).Nonempty from ⟨_,hv⟩)]
  exact Finset.le_sup' (α := ℝ) (fun w => |((through bd (remaining bd host l) w).card:ℝ)-predicted N k D l.length|) hv

theorem degreeError_nonneg (host : Finset E) (vertices : Finset V) (N k : ℕ) (D : ℝ) (l : List E) :
    0 ≤ degreeError bd host vertices N k D l := by
  by_cases h : (liveVertices bd vertices l).Nonempty
  · exact (abs_nonneg _).trans (le_degreeError bd h.choose_spec)
  · simp [degreeError, h]

theorem degreeError_le {host : Finset E} {vertices : Finset V} {N k : ℕ} {D a : ℝ} {l : List E}
    (ha : 0 ≤ a) (h : ∀ v ∈ liveVertices bd vertices l,
      |((through bd (remaining bd host l) v).card:ℝ)-predicted N k D l.length| ≤ a) :
    degreeError bd host vertices N k D l ≤ a := by
  unfold degreeError
  dsimp only
  split_ifs with live
  · exact Finset.sup'_le live _ h
  · exact ha

def stoppingRule (host : Finset E) (vertices : Finset V) (N k : ℕ) (D : ℝ) (u : ℕ)
    (l : List E) (_ : Finset E) : Bool :=
  decide (l.length < u ∧ degreeError bd host vertices N k D l ≤ predicted N k D l.length / 2)

def historyNext (l : List E) (_ : Finset E) (e : E) := l ++ [e]

def historyValid (host : Finset E) (l : List E) (H : Finset E) : Prop :=
  legal bd host l ∧ H = remaining bd host l

omit [DecidableEq E] in
theorem historyValid_nil (host : Finset E) : historyValid bd host [] host := ⟨trivial,rfl⟩

omit [DecidableEq E] in
theorem remaining_append (host : Finset E) (l z : List E) :
    remaining bd host (l++z) = remaining bd (remaining bd host l) z := by
  induction l generalizing host with
  | nil => rfl
  | cons _ _ ih => exact ih _

omit [DecidableEq E] in
theorem historyValid_step {host H : Finset E} {l : List E} (h : historyValid bd host l H)
    {e : E} (he : e ∈ H) : historyValid bd host (historyNext l H e) (afterPick bd H e) := by
  obtain ⟨h,rfl⟩ := h
  constructor
  · induction l generalizing host with
    | nil => exact ⟨he,trivial⟩
    | cons x l ih => exact ⟨h.1, ih h.2 he⟩
  · rw [historyNext, remaining_append]; rfl

/-- A removed vertex, or any vertex outside the host, has no remaining incident edge. -/
theorem through_eq_empty_of_not_live {host : Finset E} {vertices : Finset V} {l : List E} {v : V}
    (inside : ∀ e ∈ host, bd e ⊆ vertices) (hv : v ∉ liveVertices bd vertices l) :
    through bd (remaining bd host l) v = ∅ := by
  exact Finset.eq_empty_iff_forall_notMem.mpr fun f hf =>
    hv (remaining_boundary_live bd l inside (Finset.mem_filter.mp hf).1 (Finset.mem_filter.mp hf).2)

private theorem time_window {N j u : ℕ} {γ D : ℝ} (hγ : 0 < γ) (hu : (u:ℝ) ≤ (1-γ)*N)
    (hj : j < u) (hD : 0 < D) (k : ℕ) :
    j < N ∧ γ*N ≤ (N:ℝ)-j ∧ 0 < predicted N k D j ∧ predicted N k D j ≤ D := by
  have ju : (j:ℝ) < u := Nat.cast_lt.mpr hj
  have N0 : N ≠ 0 := by rintro rfl; simp at hu; linarith [Nat.cast_nonneg (α := ℝ) j]
  have Np := Nat.cast_pos (α := ℝ).mpr (Nat.pos_of_ne_zero N0)
  have a : γ*N ≤ (N:ℝ)-j := by linarith only [hu, ju]
  have b : (0:ℝ) < N-j := (mul_pos hγ Np).trans_le a
  have jN : (j:ℝ) < N := by linarith
  have ratio := div_pos b Np
  have unit : ((N:ℝ)-j)/N ≤ 1 := (div_le_one Np).mpr (sub_le_self _ (Nat.cast_nonneg _))
  exact ⟨Nat.cast_lt.mp jN, a, mul_pos hD (pow_pos ratio _),
    (mul_le_mul_of_nonneg_left (pow_le_one₀ ratio.le unit) hD.le).trans_eq (mul_one _)⟩

private theorem usable_slots {host : Finset E} {U : Finset V} {l : List E}
    (oneSlot : ∀ f ∈ host, (U.filter (· ∈ bd f)).card = 1)
    (hl : legal bd host l) (hj : l.length < U.card) :
    (liveVertices bd U l).Nonempty ∧ ((liveVertices bd U l).card:ℝ) = (U.card:ℝ)-l.length := by
  rw [← Finset.card_ne_zero, live_slots_card bd hl oneSlot, Nat.cast_sub hj.le]
  exact ⟨Nat.sub_ne_zero_of_lt hj,rfl⟩

/-- Conditional drift before the first stopped pick, with the same maximum error
and surviving-vertex set used by the stopping rule. -/
theorem running_drift {host H : Finset E} {vertices U : Finset V} {d c u : ℕ} {D γ : ℝ} {l : List E}
    (hD : 0 < D) (hγ : 0 < γ) (hu : (u:ℝ) ≤ (1-γ)*U.card)
    (slots : U ⊆ vertices) (inside : ∀ e ∈ host, bd e ⊆ vertices)
    (oneSlot : ∀ f ∈ host, (U.filter (· ∈ bd f)).card = 1)
    (uniform : ∀ f ∈ host, (bd f).card = d)
    (codeg : ∀ x y, x ≠ y → (through bd host x ∩ through bd host y).card ≤ c)
    (valid : historyValid bd host l H)
    (on : stoppingRule bd host vertices U.card (d-1) D u l H = true)
    {v : V} (hv : v ∈ liveVertices bd vertices l) :
    |meanLoss bd H v - (d-1:ℕ)*predicted U.card (d-1) D l.length/((U.card:ℝ)-l.length)| ≤
      (((d-1:ℕ):ℝ)*(8+3*((d-1:ℕ):ℝ))/γ)/U.card *
        (degreeError bd host vertices U.card (d-1) D l + c) := by
  obtain ⟨hl,rfl⟩ := valid
  obtain ⟨hj, half⟩ := of_decide_eq_true on
  obtain ⟨hN, gap, Tpos, _⟩ := time_window hγ hu hj hD (d-1)
  obtain ⟨live, hcard⟩ := usable_slots bd oneSlot hl hN
  have herr := degreeError_nonneg bd host vertices U.card (d-1) D l
  have bound := mean_at_error bd _ _ v live Tpos herr half (le_degreeError bd hv)
    (fun _ hf => remaining_oneSlot bd l oneSlot hf)
    (fun w hw => le_degreeError bd (Finset.mem_sdiff.mpr ⟨slots (Finset.mem_sdiff.mp hw).1,(Finset.mem_sdiff.mp hw).2⟩))
    (fun _ hf => remaining_uniform bd l uniform hf)
    (fun x y hxy => (remaining_codegree_le bd l x y).trans (codeg x y hxy))
    (fun _ hf _ hw => le_degreeError bd (remaining_boundary_live bd l inside hf hw))
  rw [hcard] at bound
  apply bound.trans
  let k : ℝ := (d-1:ℕ)
  let a := degreeError bd host vertices U.card (d-1) D l
  have kp : 0 ≤ k := Nat.cast_nonneg _
  have hNpos : 0 < (U.card:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hN)
  have scalar : k*(8*a+3*k*c) ≤ k*(8+3*k)*(a+c) := by
    rw [mul_assoc k (8+3*k)]
    apply mul_le_mul_of_nonneg_left _ kp
    nlinarith only [mul_nonneg kp (show 0 ≤ a from herr), Nat.cast_nonneg (α := ℝ) c]
  calc
    _ ≤ k*(8+3*k)*(a+c)/((U.card:ℝ)-l.length) := div_le_div_of_nonneg_right scalar ((mul_pos hγ hNpos).le.trans gap)
    _ ≤ k*(8+3*k)*(a+c)/(γ*U.card) := div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg kp (by positivity)) (add_nonneg herr (Nat.cast_nonneg _))) (mul_pos hγ hNpos) gap
    _ = _ := by ring

/-- Before stopping, the mean loss at every vertex is at most K D/N,
including at vertices no longer contained in any remaining edge. -/
theorem running_mean_le {host H : Finset E} {vertices U : Finset V} {d c u : ℕ} {D γ : ℝ} {l : List E}
    (hD : 0 < D) (hγ : 0 < γ) (hu : (u:ℝ) ≤ (1-γ)*U.card)
    (slots : U ⊆ vertices) (inside : ∀ e ∈ host, bd e ⊆ vertices)
    (oneSlot : ∀ f ∈ host, (U.filter (· ∈ bd f)).card = 1)
    (uniform : ∀ f ∈ host, (bd f).card = d)
    (codeg : ∀ x y, x ≠ y → (through bd host x ∩ through bd host y).card ≤ c)
    (valid : historyValid bd host l H)
    (on : stoppingRule bd host vertices U.card (d-1) D u l H = true) (v : V) :
    meanLoss bd H v ≤ (6*((d-1:ℕ):ℝ)/γ)*D/U.card := by
  obtain ⟨hl,rfl⟩ := valid
  obtain ⟨hj,half⟩ := of_decide_eq_true on
  obtain ⟨hN,gap,Tpos,Tle⟩ := time_window hγ hu hj hD (d-1)
  obtain ⟨live,hcard⟩ := usable_slots bd oneSlot hl hN
  by_cases hv : v ∈ liveVertices bd vertices l
  · let T := predicted U.card (d-1) D l.length
    let lo := ⌈T/2⌉₊
    let hi := ⌊3*T/2⌋₊
    have round_lo : T/2 ≤ (lo:ℝ) := Nat.le_ceil _
    have round_hi : (hi:ℝ) ≤ 3*T/2 := Nat.floor_le (by dsimp only [T]; positivity)
    have hilo : hi ≤ 3*lo := by
      have : (hi:ℝ) ≤ 3*lo := by linarith only [round_hi,round_lo]
      exact_mod_cast this
    have lop : 0 < lo := by
      have : (0:ℝ) < lo := lt_of_lt_of_le (half_pos Tpos) round_lo
      exact_mod_cast this
    have bounds (w : V) (hw : w ∈ liveVertices bd vertices l) :
        lo ≤ (through bd (remaining bd host l) w).card ∧ (through bd (remaining bd host l) w).card ≤ hi := by
      obtain ⟨a,b⟩ := abs_le.mp ((le_degreeError bd hw).trans half)
      exact ⟨Nat.ceil_le.mpr (by dsimp only [T]; linarith), Nat.le_floor (by dsimp only [T]; linarith)⟩
    have bound := meanLoss_le_live bd _ v live lop hilo
      (fun _ hf => remaining_oneSlot bd l oneSlot hf)
      (fun _ hw => (bounds _ (Finset.mem_sdiff.mpr ⟨slots (Finset.mem_sdiff.mp hw).1,(Finset.mem_sdiff.mp hw).2⟩)).1)
      (bounds _ hv).2 (fun _ hf => remaining_uniform bd l uniform hf)
      (fun x y hxy => (remaining_codegree_le bd l x y).trans (codeg x y hxy))
      (fun _ hf _ hw => bounds _ (remaining_boundary_live bd l inside hf hw))
    rw [hcard] at bound
    have kp : 0 ≤ ((d-1:ℕ):ℝ) := Nat.cast_nonneg _
    have Np := Nat.cast_pos (α := ℝ).mpr (Nat.zero_lt_of_lt hN)
    have hupper : (hi:ℝ) ≤ 2*D := by dsimp only [T] at round_hi; linarith only [round_hi,Tle,hD]
    apply bound.trans
    calc
      _ ≤ 3*(((d-1:ℕ):ℝ))*(2*D)/((U.card:ℝ)-l.length) := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hupper (by positivity)) ((mul_pos hγ Np).le.trans gap)
      _ ≤ 3*(((d-1:ℕ):ℝ))*(2*D)/(γ*U.card) := div_le_div_of_nonneg_left (by positivity) (mul_pos hγ Np) gap
      _ = _ := by ring
  · have hzero := through_eq_empty_of_not_live bd inside hv
    simp [meanLoss,loss,hzero]
    positivity

end DesignThresholds.Shared.Greedy
