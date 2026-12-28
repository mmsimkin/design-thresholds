module

public import DesignThresholds.Shared.GreedyDrift
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Conditional drift and deterministic error propagation for the greedy tracking argument. -/
namespace DesignThresholds.Shared.Greedy

private theorem mean_error {lo hi k c m slots edges total D : ℝ}
    (hlo : 0 < lo) (hm : lo ≤ m ∧ m ≤ hi) (hD : lo ≤ D ∧ D ≤ hi)
    (hhi : hi ≤ 3*lo) (hk : 0 ≤ k) (hc : 0 ≤ c) (hs : 0 < slots)
    (hEdges : slots*lo ≤ edges ∧ edges ≤ slots*hi)
    (hTotal : m*(k*lo) ≤ total + m*(k*(k*c)) ∧ total ≤ m*(k*hi)) :
    |total / edges - k*D / slots| ≤ k*(4*(hi-lo) + 3*k*c)/slots := by
  have hδ := sub_nonneg.mpr (hm.1.trans hm.2)
  have he := (mul_pos hs hlo).trans_le hEdges.1
  have hdiff : hi*hi - lo*lo ≤ 4*lo*(hi-lo) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hhi) hδ]
  have hmax : m*(k*hi) - lo*(k*D) ≤ k*(4*lo*(hi-lo)) := by
    nlinarith only [mul_le_mul_of_nonneg_right hm.2 (mul_nonneg hk (hlo.le.trans (hm.1.trans hm.2))),
      mul_le_mul_of_nonneg_left hD.1 (mul_nonneg hlo.le hk), mul_le_mul_of_nonneg_left hdiff hk]
  have hmin : hi*(k*D) - m*(k*lo) ≤ k*(4*lo*(hi-lo)) := by
    nlinarith only [mul_le_mul_of_nonneg_left hD.2 (mul_nonneg (hlo.le.trans (hm.1.trans hm.2)) hk),
      mul_le_mul_of_nonneg_right hm.1 (mul_nonneg hk hlo.le), mul_le_mul_of_nonneg_left hdiff hk]
  have hdelta := mul_le_mul_of_nonneg_right hEdges.1 (mul_nonneg (by positivity : 0 ≤ 4*k) hδ)
  have hcap : slots*m ≤ 3*edges := by
    linarith only [mul_le_mul_of_nonneg_left (hm.2.trans hhi) hs.le, hEdges.1]
  have hnoise := mul_le_mul_of_nonneg_right hcap (mul_nonneg hk (mul_nonneg hk hc))
  have hpos := mul_nonneg hk (hlo.le.trans hD.1)
  have ha : total*slots - k*D*edges ≤ edges*(k*(4*(hi-lo)+3*k*c)) := by
    nlinarith only [mul_le_mul_of_nonneg_left hTotal.2 hs.le, mul_le_mul_of_nonneg_left hmax hs.le,
      mul_le_mul_of_nonneg_right hEdges.1 hpos, hdelta, mul_nonneg he.le (mul_nonneg hk (mul_nonneg hk hc))]
  have hb : k*D*edges - total*slots ≤ edges*(k*(4*(hi-lo)+3*k*c)) := by
    nlinarith only [mul_le_mul_of_nonneg_left hTotal.1 hs.le, mul_le_mul_of_nonneg_left hmin hs.le,
      mul_le_mul_of_nonneg_right hEdges.2 hpos, hdelta, hnoise]
  rw [div_sub_div _ _ he.ne' hs.ne', abs_div, abs_of_pos (mul_pos he hs), div_le_div_iff₀ (mul_pos he hs) hs]
  have hab := abs_le.mpr ⟨by linarith only [hb], ha⟩
  simpa only [mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_right hab hs.le

/-- With actual degrees in [lo, hi] and hi ≤ 3 lo, the conditional expected loss
tracks (d−1)D per live slot with an explicit error for any central degree D in this interval. -/
theorem conditional_mean {E V : Type*} [DecidableEq E] [DecidableEq V] (bd : E → Finset V)
    (H : Finset E) (slots : Finset V) (v : V) {d c lo hi : ℕ} {D : ℝ}
    (hs : slots.Nonempty) (hlo : 0 < lo) (hhi : hi ≤ 3*lo) (hD : lo ≤ D ∧ D ≤ hi)
    (live : lo ≤ (through bd H v).card ∧ (through bd H v).card ≤ hi)
    (oneSlot : ∀ t ∈ H, (slots.filter (· ∈ bd t)).card = 1)
    (slotDegrees : ∀ x ∈ slots, lo ≤ (through bd H x).card ∧ (through bd H x).card ≤ hi)
    (uniform : ∀ t ∈ H, (bd t).card = d)
    (codeg : ∀ x y, x ≠ y → (through bd H x ∩ through bd H y).card ≤ c)
    (degrees : ∀ f ∈ H, ∀ u ∈ bd f, lo ≤ (through bd H u).card ∧ (through bd H u).card ≤ hi) :
    |((∑ t ∈ H, loss bd H v t : ℕ) : ℝ) / H.card - (d-1 : ℕ)*D/slots.card| ≤
      ((d-1 : ℕ):ℝ)*(4*((hi:ℝ)-lo) + 3*((d-1 : ℕ):ℝ)*c)/slots.card := by
  have hL := Finset.sum_le_sum (s := slots) fun x hx => (slotDegrees x hx).1
  have hU := Finset.sum_le_sum (s := slots) fun x hx => (slotDegrees x hx).2
  rw [← card_eq_slot_sum bd H slots oneSlot] at hL hU
  simp only [Finset.sum_const, nsmul_eq_mul] at hL hU
  have ht := drift_bounds bd v uniform codeg degrees
  apply mean_error (m := ((through bd H v).card : ℝ)) (by exact_mod_cast hlo)
    (by exact_mod_cast live) hD (by exact_mod_cast hhi) (by positivity) (by positivity)
    (Nat.cast_pos.mpr hs.card_pos)
  · exact ⟨by exact_mod_cast hL, by exact_mod_cast hU⟩
  · exact ⟨by exact_mod_cast ht.1, by exact_mod_cast ht.2⟩

/-- The real degree trajectory needs no integer rounding error. Only the
underlying incidence counts use integer endpoints. -/
theorem mean_at_error {E V : Type*} [DecidableEq E] [DecidableEq V] (bd : E → Finset V)
    (H : Finset E) (slots : Finset V) (v : V) {d c : ℕ} {D e : ℝ}
    (hs : slots.Nonempty) (hD : 0 < D) (he : 0 ≤ e) (half : e ≤ D/2)
    (live : |((through bd H v).card:ℝ)-D| ≤ e)
    (oneSlot : ∀ t ∈ H, (slots.filter (· ∈ bd t)).card = 1)
    (slotDegrees : ∀ x ∈ slots, |((through bd H x).card:ℝ)-D| ≤ e)
    (uniform : ∀ t ∈ H, (bd t).card = d)
    (codeg : ∀ x y, x ≠ y → (through bd H x ∩ through bd H y).card ≤ c)
    (degrees : ∀ f ∈ H, ∀ u ∈ bd f, |((through bd H u).card:ℝ)-D| ≤ e) :
    |((∑ t ∈ H, loss bd H v t : ℕ) : ℝ)/H.card - (d-1:ℕ)*D/slots.card| ≤
      ((d-1:ℕ):ℝ)*(8*e+3*((d-1:ℕ):ℝ)*c)/slots.card := by
  let k := d-1
  let m : ℝ := (through bd H v).card
  have convertBounds (n : ℕ) (h : |(n:ℝ)-D| ≤ e) : D-e ≤ n ∧ (n:ℝ) ≤ D+e := by
    obtain ⟨l,u⟩ := abs_le.mp h
    exact ⟨by linarith,by linarith⟩
  have counts := drift_bounds bd (d := d) (c := c) (lo := ⌈D-e⌉₊) (hi := ⌊D+e⌋₊) v uniform codeg (by
    intro f hf u hu
    obtain ⟨l,r⟩ := convertBounds _ (degrees f hf u hu)
    exact ⟨Nat.ceil_le.mpr l,Nat.le_floor r⟩)
  have castLow := (Nat.cast_le (α := ℝ)).mpr counts.1
  have castHigh := (Nat.cast_le (α := ℝ)).mpr counts.2
  push_cast only [Nat.cast_mul,Nat.cast_add] at castLow castHigh
  have mpos : 0 ≤ m := Nat.cast_nonneg _
  have kp : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have htotal : m*(k*(D-e)) ≤ ((∑ t ∈ H, loss bd H v t : ℕ) : ℝ) + m*(k*(k*c)) ∧
      ((∑ t ∈ H, loss bd H v t : ℕ) : ℝ) ≤ m*(k*(D+e)) :=
    ⟨(mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Nat.le_ceil (D-e)) kp) mpos).trans castLow,
      castHigh.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Nat.floor_le (by linarith : 0 ≤ D+e)) kp) mpos)⟩
  have low := Finset.sum_le_sum (s := slots) (fun x hx => (convertBounds _ (slotDegrees x hx)).1)
  have up := Finset.sum_le_sum (s := slots) (fun x hx => (convertBounds _ (slotDegrees x hx)).2)
  rw [← Nat.cast_sum, ← card_eq_slot_sum bd H slots oneSlot] at low up
  simp only [Finset.sum_const, nsmul_eq_mul] at low up
  have ans := mean_error (m := m) (lo := D-e) (hi := D+e) (D := D) (by linarith)
    (convertBounds _ live) ⟨by linarith,by linarith⟩ (by linarith) kp (Nat.cast_nonneg (α := ℝ) c)
    (Nat.cast_pos.mpr hs.card_pos) ⟨low,up⟩ htotal
  convert ans using 1
  dsimp only [k]
  ring

/-- The discrete error inequality up to and including a prospective stopping time.
The loss from iterating it up to N steps is at most exp(C). -/
theorem tracking_prefix (e : ℕ → ℝ) {N t : ℕ} {B C : ℝ}
    (hN : 0 < N) (ht : t ≤ N) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (rec : ∀ j ≤ t, e j ≤ B + C/N * ∑ i ∈ Finset.range j, e i) :
    e t ≤ B * Real.exp C := by
  let a := C/(N:ℝ)
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have ha : 0 ≤ a := div_nonneg hC hN'.le
  have h (j : ℕ) (hj : j ≤ t) :
      B + a * ∑ i ∈ Finset.range j, e i ≤ B * (1+a)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : j ≤ t := by omega
      have prev := ih hj'
      have step := mul_le_mul_of_nonneg_left ((rec j hj').trans prev) ha
      rw [Finset.sum_range_succ, pow_succ]
      linarith only [prev, step]
  have he : 1+a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
  have hexp : (1+a)^t ≤ Real.exp C := by
    apply (pow_le_pow_left₀ (by positivity) he t).trans
    rw [← Real.exp_natCast_mul, Real.exp_le_exp]
    calc
      (t:ℝ)*a ≤ (N:ℝ)*a := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) ha
      _ = C := by dsimp [a]; field_simp
  exact ((rec t le_rfl).trans (h _ le_rfl)).trans (mul_le_mul_of_nonneg_left hexp hB)

end DesignThresholds.Shared.Greedy
