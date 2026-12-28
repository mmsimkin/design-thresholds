module

public import DesignThresholds.Shared.FreshRestriction
public import DesignThresholds.FreshSteps

@[expose] public section

/-! Iteration of the §5 word restriction. Each step sees only the bits in its slot.
The evolving state carries a legal run and a nonempty family. -/
noncomputable section
namespace DesignThresholds.Shared.Restriction

open Bernoulli
variable {E I : Type*} [DecidableEq E] [DecidableEq I]

/-- A common set of occupied input slots. -/
structure Input (E I : Type*) [DecidableEq I] where
  slot : E → I
  slots : Finset I
  original : Finset (Finset E)
  nonempty : original.Nonempty
  occupied : ∀ M ∈ original, M.image slot = slots
  unique : ∀ M ∈ original, Set.InjOn slot (M : Set E)

namespace Input

variable (F : Input E I)

def pool (i : I) := (F.original.biUnion id).filter (fun e => F.slot e = i)

theorem pool_disjoint {i j : I} (hne : i ≠ j) : Disjoint (F.pool i) (F.pool j) :=
  Finset.disjoint_left.mpr (fun {_} hi hj => hne
    ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2))

/-- A run checkpoint records the exposed bits explicitly. -/
structure State (F : Input E I) where
  processed : Finset I
  retained : Finset E
  deleted : Finset E
  words : Finset (Finset E)
  run : Run F.slot retained F.original processed deleted words
  live : words.Nonempty

def start : F.State := ⟨∅, ∅, ∅, F.original, Run.start, F.nonempty⟩

def mass (Λ : ℝ) (s : F.State) := familyMass F.slots.card Λ s.words

theorem start_mass (Λ : ℝ) : F.mass Λ F.start = F.original.card := by
  have hc (M : Finset E) (hm : M ∈ F.original) : M.card = F.slots.card :=
    (Finset.card_image_of_injOn (F.unique M hm)).symm.trans (congrArg Finset.card (F.occupied M hm))
  unfold mass familyMass
  change ∑ M ∈ F.original, wordWeight F.slots.card Λ M = _
  calc
    _ = ∑ _ ∈ F.original, (1:ℝ) := Finset.sum_congr rfl (fun _ hm => by simp [wordWeight, hc _ hm])
    _ = _ := by simp

theorem mass_pos {Λ : ℝ} (hΛ : 0 < Λ) (s : F.State) : 0 < F.mass Λ s :=
  Finset.sum_pos (fun _ _ => pow_pos hΛ _) s.live

private theorem original_superword (s : F.State) (P : Finset E) (hp : P ∈ s.words) :
    ∃ M ∈ F.original, P ⊆ M := by
  obtain ⟨M, hm, incl, _⟩ := (s.run.invariant P hp).2 ∅ (Finset.empty_subset _) (by simp)
  rw [Finset.sdiff_empty] at incl
  exact ⟨M, hm, Finset.subset_union_right.trans incl⟩

/-- All constants in the finite trial are fixed before exposing the slots. -/
structure Rates where
  p : ℝ
  h : ℝ
  Λ : ℝ
  degree : ℝ
  hp : 0 < p
  hp' : p ≤ 1
  hh : 2 ≤ h
  hΛ : 0 < Λ
  scale : p * Λ = h^8
  degree_pos : 0 < degree

def Rates.error (b : Rates) := max (b.h * (1 + Real.exp 1 * b.h) * Real.exp (-b.h)) (16/b.h^4)
def Rates.goodFactor (b : Rates) := 1-2/b.h
def Rates.floorFactor (b : Rates) := min 1 (b.Λ/b.degree)

theorem successor (b : Rates) (s : F.State) (i : I) (hi : i ∈ F.slots)
    (fresh : i ∉ s.processed) (degree : (F.pool i).card ≤ b.degree) :
    ∃ next : Finset E → F.State,
      (∀ H, (next H).processed = insert i s.processed ∧
        (next H).retained = (s.retained \ F.pool i) ∪ (H ∩ F.pool i) ∧
        b.floorFactor * F.mass b.Λ s ≤ F.mass b.Λ (next H)) ∧
      prob (F.pool i) b.p (fun H => 2*F.mass b.Λ s ≤ b.h*(F.mass b.Λ s - F.mass b.Λ (next H))) ≤
        b.error := by
  classical
  have here (x : E) (hx : x ∈ F.pool i) := (Finset.mem_filter.mp hx).2
  have complete (P : Finset E) (hp : P ∈ s.words) (e : E) (he : e ∈ P) (hs : F.slot e = i) :
      e ∈ F.pool i := by
    obtain ⟨M, hm, hinc⟩ := F.original_superword s P hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨M, hm, hinc he⟩, hs⟩
  have full (P : Finset E) (hp : P ∈ s.words) : ∃ e ∈ F.pool i, e ∈ P := by
    have ht := s.run.unprocessed (fun M hm => (F.occupied M hm).symm.subset) P hp
    obtain ⟨e, he, hs⟩ := Finset.mem_image.mp (ht (Finset.mem_sdiff.mpr ⟨hi, fresh⟩))
    exact ⟨e, complete P hp e he hs, he⟩
  have bound (P : Finset E) (hp : P ∈ s.words) : P.card ≤ F.slots.card := by
    obtain ⟨M, hm, hin⟩ := F.original_superword s P hp
    rw [← F.occupied M hm, Finset.card_image_of_injOn (F.unique M hm)]
    exact Finset.card_le_card hin
  obtain ⟨e, _, g, live, floor, tail⟩ := s.run.fresh_restriction fresh F.unique s.live
    (F.pool i) here full complete F.slots.card bound b.hp b.hp' b.hh (F.mass_pos b.hΛ s) b.hΛ.le b.scale rfl
  let Z := F.mass b.Λ s
  let d := familyMass F.slots.card b.Λ (deletionFamily s.words e)
  have h (H : Finset E) := live (H ∩ F.pool i) Finset.inter_subset_right
  choose Q W hn runs masses using h
  let next (H : Finset E) : F.State :=
    ⟨insert i s.processed, (s.retained \ F.pool i) ∪ (H ∩ F.pool i), Q H, W H, runs H, hn H⟩
  refine ⟨next, fun H => ⟨rfl, rfl, ?_⟩, ?_⟩
  · change b.floorFactor * Z ≤ familyMass F.slots.card b.Λ (W H)
    rw [masses]
    apply le_trans _ (le_max_left _ _)
    have hd : 0 ≤ d := Finset.sum_nonneg (fun _ _ => (pow_pos b.hΛ _).le)
    have hu := mul_le_mul_of_nonneg_right degree hd
    have hZ := (F.mass_pos b.hΛ s).le
    apply (mul_le_mul_of_nonneg_right (min_le_right _ _) hZ).trans
    rw [div_mul_eq_mul_div, div_le_iff₀ b.degree_pos]
    linarith only [hu, floor]
  · apply le_trans _ tail
    rw [← expect_indicator, ← expect_indicator]
    apply expect_mono _ b.hp.le b.hp'
    intro H hH
    have heq := masses H
    rw [Finset.inter_eq_left.mpr hH] at heq
    change (if 2*Z ≤ b.h*(Z-familyMass F.slots.card b.Λ (W H)) then _ else _) ≤ _
    rw [heq]

/-- A slot test has a deterministic state update, even at an out-of-order or repeated
slot. Only distinct occupied slots will be used in a complete restriction. -/
def trial (b : Rates) (i : I) (degree : (F.pool i).card ≤ b.degree) : Trial E F.State := by
  classical
  let next (s : F.State) :=
    if h : i ∈ F.slots ∧ i ∉ s.processed then
      (F.successor b s i h.1 h.2 degree).choose else fun _ => s
  exact ⟨F.pool i, fun s H => 2*F.mass b.Λ s ≤ b.h*(F.mass b.Λ s - F.mass b.Λ (next s H)), next⟩

private theorem trial_estimates (b : Rates) (i : I) (degree : (F.pool i).card ≤ b.degree) (s : F.State) :
    (∀ H, b.floorFactor * F.mass b.Λ s ≤ F.mass b.Λ ((F.trial b i degree).advance s H)) ∧
    prob (F.pool i) b.p ((F.trial b i degree).fails s) ≤ b.error := by
  classical
  by_cases hi : i ∈ F.slots ∧ i ∉ s.processed
  · obtain ⟨floor, tail⟩ := (F.successor b s i hi.1 hi.2 degree).choose_spec
    exact ⟨fun H => by simpa [trial, hi] using (floor H).2.2,
      by simpa [trial, hi] using tail⟩
  · simp only [trial, dite_eq_right hi, sub_self, mul_zero]
    refine ⟨fun _ => (mul_le_of_le_one_left (F.mass_pos b.hΛ s).le (min_le_left _ _)), ?_⟩
    have hn : ¬ 2 * F.mass b.Λ s ≤ 0 := not_le.mpr (mul_pos (by norm_num) (F.mass_pos b.hΛ s))
    rw [← expect_indicator]
    simp only [ite_eq_right hn, expect_const]
    exact (by positivity : (0:ℝ) ≤ 16/b.h^4).trans (le_max_right _ _)

/-- The endpoint after repeatedly using the current sample restriction. -/
def finish (b : Rates) (degree : ∀ i, (F.pool i).card ≤ b.degree)
    (order : List I) (s : F.State) (H : Finset E) : F.State :=
  match order with
  | [] => s
  | i :: rest => finish b degree rest ((F.trial b i (degree i)).advance s (H ∩ F.pool i)) H

private theorem trial_geometry (b : Rates) (i : I) (hi : i ∈ F.slots)
    (degree : (F.pool i).card ≤ b.degree) (s : F.State) (H : Finset E)
    (host : H ⊆ F.original.biUnion id)
    (prior : s.retained = H.filter (fun e => F.slot e ∈ s.processed)) :
    let next := (F.trial b i degree).advance s (H ∩ F.pool i)
    next.processed = insert i s.processed ∧ next.retained = H.filter (fun e => F.slot e ∈ next.processed) := by
  classical
  by_cases fresh : i ∉ s.processed
  · have good := (F.successor b s i hi fresh degree).choose_spec.1 (H ∩ F.pool i)
    simp only [trial, dite_eq_left (And.intro hi fresh)]
    refine ⟨good.1, ?_⟩
    rw [good.2.1, good.1, prior]
    ext x
    by_cases hx : x ∈ H
    · simp [hx, pool, host hx, or_comm]
      tauto
    · simp [hx]
  · have hem : i ∈ s.processed := not_not.mp fresh
    simp [trial, fresh, Finset.insert_eq_of_mem hem, prior]

private theorem geometry (b : Rates) (degree : ∀ i, (F.pool i).card ≤ b.degree)
    (order : List I) (inside : ∀ i ∈ order, i ∈ F.slots) (s : F.State) (H : Finset E)
    (host : H ⊆ F.original.biUnion id)
    (prior : s.retained = H.filter (fun e => F.slot e ∈ s.processed)) :
    let last := F.finish b degree order s H
    last.processed = order.toFinset ∪ s.processed ∧
      last.retained = H.filter (fun e => F.slot e ∈ last.processed) := by
  induction order generalizing s with
  | nil => exact ⟨by simp [finish], prior⟩
  | cons i rest ih =>
    have front := F.trial_geometry b i (inside _ List.mem_cons_self) (degree i) s H host prior
    have last := ih (fun j hj => inside _ (List.mem_cons_of_mem _ hj)) _ front.2
    exact ⟨by simpa [finish, front.1, Finset.union_insert] using last.1, last.2⟩

private theorem mem_pools (b : Rates) (degree : ∀ i, (F.pool i).card ≤ b.degree) (order : List I) (x : E) :
    x ∈ Trial.pools (order.map (fun i => F.trial b i (degree i))) ↔
      x ∈ F.original.biUnion id ∧ F.slot x ∈ order := by
  induction order with
  | nil => simp [Trial.pools]
  | cons i rest ih =>
    simp only [List.map_cons, Trial.pools, Finset.mem_union, List.mem_cons, ih]
    change (_ ∈ F.pool i ∨ _) ↔ _
    simp only [pool, Finset.mem_filter]
    tauto

private theorem fresh_pools (b : Rates) (degree : ∀ i, (F.pool i).card ≤ b.degree) (order : List I)
    (nd : order.Nodup) : Trial.fresh (order.map (fun i => F.trial b i (degree i))) := by
  induction order with
  | nil => trivial
  | cons i rest ih =>
    obtain ⟨hn, hd⟩ := List.nodup_cons.mp nd
    refine ⟨Finset.disjoint_left.mpr (fun {x} hx hy => ?_), ih hd⟩
    have hs : F.slot x = i := (Finset.mem_filter.mp hx).2
    exact hn (hs ▸ ((F.mem_pools b degree rest x).mp hy).2)

private theorem conditional_steps (b : Rates) (degree : ∀ i, (F.pool i).card ≤ b.degree)
    (order : List I) (s : F.State) :
    Trial.conditional b.p b.error (order.map (fun i => F.trial b i (degree i))) s := by
  induction order generalizing s with
  | nil => trivial
  | cons i rest ih => exact ⟨(F.trial_estimates b i (degree i) s).2, fun _ _ => ih _⟩

private theorem mass_product (b : Rates) (degree : ∀ i, (F.pool i).card ≤ b.degree)
    (order : List I) (s : F.State) (H : Finset E) :
    F.mass b.Λ s * b.goodFactor^order.length *
      b.floorFactor^(Trial.badCount (order.map (fun i => F.trial b i (degree i))) s H) ≤
        F.mass b.Λ (F.finish b degree order s H) := by
  classical
  have hh : 0 < b.h := by linarith only [b.hh]
  have ha : 0 ≤ b.goodFactor := sub_nonneg.mpr ((div_le_one hh).mpr b.hh)
  have hf : 0 ≤ b.floorFactor := le_min (by norm_num) (div_nonneg b.hΛ.le b.degree_pos.le)
  induction order generalizing s with
  | nil => simp [Trial.badCount, finish]
  | cons i rest ih =>
    let t := F.trial b i (degree i)
    let part := H ∩ F.pool i
    let s' := t.advance s part
    let bad := if t.fails s part then 1 else 0
    have score : F.mass b.Λ s * b.goodFactor * b.floorFactor^bad ≤ F.mass b.Λ s' := by
      by_cases fail : t.fails s part
      · simp only [bad, ite_eq_left fail, pow_one]
        apply le_trans _ ((F.trial_estimates b i _ s).1 part)
        have ha1 : b.goodFactor ≤ 1 := sub_le_self _ (div_nonneg (by norm_num) hh.le)
        have hw := mul_le_of_le_one_right (F.mass_pos b.hΛ s).le ha1
        linarith only [mul_le_mul_of_nonneg_right hw hf]
      · simp only [bad, ite_eq_right fail, pow_zero, mul_one]
        have gt : b.h * (F.mass b.Λ s - F.mass b.Λ s') < 2 * F.mass b.Λ s := lt_of_not_ge fail
        apply le_of_mul_le_mul_left (a := b.h) _ hh
        have cancel : b.h * b.goodFactor = b.h-2 := by
          unfold Rates.goodFactor
          field_simp
        linarith only [gt, congrArg (fun a => a*F.mass b.Λ s) cancel]
    apply le_trans _ (ih s')
    change F.mass b.Λ s * b.goodFactor^(rest.length+1) *
      b.floorFactor^(bad + Trial.badCount _ s' H) ≤ _
    rw [pow_succ, pow_add]
    have hn := mul_le_mul_of_nonneg_right score (pow_nonneg ha rest.length)
    have ht := mul_le_mul_of_nonneg_right hn
      (pow_nonneg hf (Trial.badCount (rest.map (fun j => F.trial b j (degree j))) s' H))
    linarith only [ht]

/-- There exists a terminal word family of the specified minimum weight for the
actual retained set H. Its global deletion matching Q may depend on H. -/
def reachesMass (b : Rates) (z : ℝ) (H : Finset E) : Prop :=
  ∃ Q W, W.Nonempty ∧ Run F.slot H F.original F.slots Q W ∧ z ≤ familyMass F.slots.card b.Λ W

/-- A finite full-run bound. In one Bernoulli sample of the original symbols, failure
to obtain a legal terminal family of mass at least |F| (1−2/h)^m min(1,Λ/D)^k
has probability at most (1+δ)^m/2^k. Here δ is the explicit one-slot error, m is the
number of occupied slots, and D bounds the number of candidate symbols per slot. -/
theorem mass_tail (b : Rates) (degree : ∀ i, (F.pool i).card ≤ b.degree)
    (order : List I) (nd : order.Nodup) (covers : order.toFinset = F.slots) (k : ℕ) :
    (2:ℝ)^k * prob (F.original.biUnion id) b.p (fun H =>
      ¬ F.reachesMass b (F.original.card * b.goodFactor^F.slots.card * b.floorFactor^k) H) ≤
      (1+b.error)^F.slots.card := by
  classical
  let seq := order.map (fun i => F.trial b i (degree i))
  have inside (i : I) (hi : i ∈ order) : i ∈ F.slots := covers ▸ List.mem_toFinset.mpr hi
  have len : F.slots.card = order.length := by
    rw [← covers, List.toFinset_card_of_nodup nd]
  have used {e : E} (he : e ∈ F.original.biUnion id) : F.slot e ∈ F.slots := by
    obtain ⟨M, hm, heM⟩ := Finset.mem_biUnion.mp he
    rw [← F.occupied M hm]
    exact Finset.mem_image_of_mem _ heM
  have pools_eq : Trial.pools seq = F.original.biUnion id := by
    ext e
    rw [F.mem_pools]
    exact ⟨And.left, fun he => ⟨he, List.mem_toFinset.mp (covers.symm ▸ used he)⟩⟩
  have impl (H : Finset E) (hH : H ⊆ F.original.biUnion id)
      (bad : ¬ F.reachesMass b (F.original.card * b.goodFactor^F.slots.card * b.floorFactor^k) H) :
      k ≤ Trial.badCount seq F.start H := by
    by_contra! few
    let last := F.finish b degree order F.start H
    have geo := F.geometry b degree order inside F.start H hH (by simp [start])
    have processed : last.processed = F.slots := by simpa [last, start, covers] using geo.1
    have kept : last.retained = H := by
      have hgeo : last.retained = H.filter (fun e => F.slot e ∈ last.processed) := geo.2
      rw [hgeo, processed]
      exact Finset.filter_true_of_mem (fun e he => used (hH he))
    have run := last.run
    rw [processed, kept] at run
    apply bad
    refine ⟨last.deleted, last.words, last.live, run, ?_⟩
    have lower := F.mass_product b degree order F.start H
    rw [F.start_mass] at lower
    have hf := le_min (by norm_num : (0:ℝ) ≤ 1) (div_nonneg b.hΛ.le b.degree_pos.le)
    have hpow := pow_le_pow_of_le_one hf (min_le_left _ _) few.le
    have hh : 0 < b.h := by linarith only [b.hh]
    have ha : 0 ≤ b.goodFactor := sub_nonneg.mpr ((div_le_one hh).mpr b.hh)
    rw (occs := .pos [1]) [len]
    exact (mul_le_mul_of_nonneg_left hpow (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ha _))).trans lower
  have hδ : 0 ≤ b.error := (by positivity : (0:ℝ) ≤ 16/b.h^4).trans (le_max_right _ _)
  have tail := Trial.failure_tail seq F.start b.hp.le b.hp' hδ (F.fresh_pools b degree order nd)
    (F.conditional_steps b degree order F.start) k
  rw [pools_eq, show seq.length = F.slots.card by simp [seq, len]] at tail
  apply le_trans _ tail
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← expect_indicator, ← expect_indicator]
  apply expect_mono _ b.hp.le b.hp'
  intro H hH
  by_cases hb : ¬ F.reachesMass b (F.original.card * b.goodFactor^F.slots.card * b.floorFactor^k) H
  · simp [hb, impl H hH hb]
  · simp [hb]
    split_ifs <;> norm_num

end Input
end DesignThresholds.Shared.Restriction
