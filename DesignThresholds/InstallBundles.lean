module

public import DesignThresholds.BundleSampling

@[expose] public section

/-! The per-face counters and states of the physical §6 installation
procedure. All lists are drawn once. Only current bundles reach the update. -/
noncomputable section
open Classical
namespace DesignThresholds.ArmLists
open Bernoulli
variable {I B X S : Type*} [DecidableEq I] [DecidableEq B]

/-- Q is the fixed collection of all possible tagged incidences (face, block).
Each state chooses the root and the available placement family before looking
at its arm lists. The update can repair, cancel, stop, or issue a new root. -/
structure Installation (I B X S : Type*) where
  faces : Finset I
  host : Finset (I × B)
  roots : S → Finset I
  options : S → Finset X
  code : S → X → Finset (I × B)
  update : S → Finset (Bit I B) → Option (ℕ × X) → S

namespace Installation
variable (D : Installation I B X S)

def localPool (s : S) := D.host.filter fun e => e.1 ∈ D.roots s

def enabled (M : ℕ) (s : S) (u : I → ℕ) : Prop :=
  (D.roots s).Nonempty ∧ D.roots s ⊆ D.faces ∧ ∀ i ∈ D.roots s, u i < M

def spend (s : S) (u : I → ℕ) (i : I) := if i ∈ D.roots s then u i+1 else u i

/-- All unused entries, including every list through faces not yet requested. -/
def unread (M L : ℕ) (u : I → ℕ) : Finset (Bit I B) :=
  ((Finset.range M).biUnion (fun k => batch (fun _ => k) D.host L)).filter
    fun b => u b.2.1.1 ≤ b.2.2

theorem mem_unread {M L : ℕ} {u : I → ℕ} {l k : ℕ} {e : I × B} :
    (l,e,k) ∈ D.unread M L u ↔ l < L ∧ e ∈ D.host ∧ u e.1 ≤ k ∧ k < M := by
  simp [unread,mem_batch,and_assoc,and_comm,and_left_comm]

theorem batch_unread {M L : ℕ} {s : S} {u : I → ℕ} (live : D.enabled M s u) :
    batch u (D.localPool s) L ⊆ D.unread M L u := by
  rintro ⟨l,e,k⟩ hb
  obtain ⟨hl,he,rfl⟩ := mem_batch.mp hb
  obtain ⟨hhost,root⟩ := Finset.mem_filter.mp he
  exact D.mem_unread.mpr ⟨hl,hhost,le_rfl,live.2.2 e.1 root⟩

theorem unread_spend (M L : ℕ) (s : S) (u : I → ℕ) :
    D.unread M L (D.spend s u) ⊆ D.unread M L u \ batch u (D.localPool s) L := by
  rintro ⟨l,e,k⟩ h
  obtain ⟨hl,he,after,top⟩ := D.mem_unread.mp h
  have before : u e.1 ≤ D.spend s u e.1 := by unfold spend; split <;> omega
  refine Finset.mem_sdiff.mpr ⟨D.mem_unread.mpr ⟨hl,he,before.trans after,top⟩,?_⟩
  intro read
  obtain ⟨_,hroot,rfl⟩ := mem_batch.mp read
  rw [spend,ite_eq_left (Finset.mem_filter.mp hroot).2] at after
  omega

/-- One attempted installation. The winner belongs to the available family
and all selected arms occur in a single trial. Every root counter is charged
on success and on failure. A stopped state pads the remaining steps. -/
def exposure (M L : ℕ) : Exposure (Bit I B) (S × (I → ℕ)) where
  pool st := if D.enabled M st.1 st.2 then batch st.2 (D.localPool st.1) L else ∅
  fails st H := D.enabled M st.1 st.2 ∧ winner st.2 (D.options st.1) (D.code st.1) L H = none
  advance st H := if D.enabled M st.1 st.2 then
    (D.update st.1 H (winner st.2 (D.options st.1) (D.code st.1) L H), D.spend st.1 st.2)
    else st

/-- The geometric hypotheses need only hold on reachable enabled states.
Closure allows every outcome of precisely the queried bundles. -/
structure Supply (M L : ℕ) (p c : ℝ) (good : S → (I → ℕ) → Prop) : Prop where
  inside : ∀ s u, good s u → D.enabled M s u → ∀ x ∈ D.options s, D.code s x ⊆ D.localPool s
  one : ∀ s u, good s u → D.enabled M s u →
    c ≤ prob (D.localPool s) p (fun H => ∃ x ∈ D.options s, D.code s x ⊆ H)
  closed : ∀ s u, good s u → D.enabled M s u → ∀ H ⊆ batch u (D.localPool s) L,
    good (D.update s H (winner u (D.options s) (D.code s) L H)) (D.spend s u)

theorem fresh {M L : ℕ} {p c : ℝ} {good : S → (I → ℕ) → Prop}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (h : D.Supply M L p c good) (k : ℕ)
    {s : S} {u : I → ℕ} (hg : good s u) {Q : Finset (Bit I B)} (room : D.unread M L u ⊆ Q) :
    (D.exposure M L).Fresh p (Real.exp (-c*L)) k (s,u) Q := by
  induction k generalizing s u Q with
  | zero => trivial
  | succ k ih =>
    by_cases live : D.enabled M s u
    · have pool : (D.exposure M L).pool (s,u) = batch u (D.localPool s) L := by simp [exposure,live]
      refine ⟨pool ▸ (D.batch_unread live).trans room,?_,?_⟩
      · rw [pool]
        simpa only [exposure,live,true_and] using
          winner_failure u (D.options s) (D.code s) (D.localPool s) L hp hp'
            (h.inside s u hg live) (h.one s u hg live)
      · rw [pool]
        intro F hF
        rw [show (D.exposure M L).advance (s,u) F =
          (D.update s F (winner u (D.options s) (D.code s) L F),D.spend s u) by simp [exposure,live]]
        apply ih (h.closed s u hg live F hF)
        exact (D.unread_spend M L s u).trans (fun _ h => Finset.mem_sdiff.mpr
          ⟨room (Finset.mem_sdiff.mp h).1,(Finset.mem_sdiff.mp h).2⟩)
    · have pool : (D.exposure M L).pool (s,u) = ∅ := by simp [exposure,live]
      refine ⟨pool ▸ Finset.empty_subset _,?_,?_⟩
      · rw [pool]
        simp [exposure,live,prob,(Real.exp_pos _).le]
      · rw [pool,Finset.sdiff_empty]
        intro F _
        simpa [exposure,live] using ih (Q := Q) hg room

/-- Mean-plus-deviation estimate over the initial full physical array. The
failure count refers to the same pre-generated bits at every prefix. -/
theorem failure_budget {M L : ℕ} {p c z T : ℝ} {good : S → (I → ℕ) → Prop}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hc : 0 ≤ c) (h : D.Supply M L p c good) {s : S}
    (start : good s (fun _ => 0)) (k : ℕ) (hT : 0 < T) (cap : (k:ℝ) ≤ T)
    (hz : 0 ≤ z) (hz' : z ≤ 2*T) :
    prob (D.unread M L (fun _ => 0)) p (fun H => ∃ l ≤ k,
      k*Real.exp (-c*L)+z ≤ (D.exposure M L).count l (s,fun _ => 0) H) ≤
        Real.exp (-(z^2)/(4*T)) :=
  (D.exposure M L).prefix_azuma hp hp' (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (Nat.cast_nonneg _)))
    (D.fresh hp hp' h k start (Finset.Subset.refl _)) hT cap hz hz'

/-- Remaining face-bundle pairs. Every enabled installation spends at least
one, whether it succeeds or fails. -/
def remaining (M : ℕ) (u : I → ℕ) : ℕ := ∑ i ∈ D.faces, (M-u i)

omit [DecidableEq B] in
theorem remaining_spend {M : ℕ} {s : S} {u : I → ℕ} (live : D.enabled M s u) :
    D.remaining M (D.spend s u) < D.remaining M u := by
  obtain ⟨i,hi⟩ := live.1
  apply Finset.sum_lt_sum
  · intro j _
    unfold spend
    split <;> omega
  · refine ⟨i,live.2.1 hi,?_⟩
    have avail := live.2.2 i hi
    rw [spend,ite_eq_left hi]
    omega

/-- State reached under a fixed pre-generated sample after k padded steps. -/
def run (M L : ℕ) : ℕ → (S × (I → ℕ)) → Finset (Bit I B) → S × (I → ℕ)
  | 0, st, _ => st
  | k+1, st, H =>
    let A := D.exposure M L
    run M L k (A.advance st (H∩A.pool st)) (H \ A.pool st)

theorem stopped {M L : ℕ} (k : ℕ) (s : S) (u : I → ℕ) (H : Finset (Bit I B))
    (time : D.remaining M u ≤ k) :
    ¬ D.enabled M (D.run M L k (s,u) H).1 (D.run M L k (s,u) H).2 := by
  induction k generalizing s u H with
  | zero =>
    intro h
    have lt := D.remaining_spend h
    change D.remaining M _ < D.remaining M u at lt
    omega
  | succ k ih =>
    by_cases h : D.enabled M s u
    · have cap := D.remaining_spend h
      simp only [run,exposure,ite_eq_left h]
      exact ih _ _ _ (by omega)
    · have unchanged (j : ℕ) (F : Finset (Bit I B)) : D.run M L j (s,u) F = (s,u) := by
        induction j generalizing F with
        | zero => rfl
        | succ j ih => simp [run,exposure,h,ih]
      rw [unchanged]
      exact h

/-- No history can contain more than M|faces| attempts, even if cancellation
or a failed trial changes all later roots. -/
theorem initial_stopped (M L : ℕ) (s : S) (H : Finset (Bit I B)) :
    let t := D.run M L (M*D.faces.card) (s,fun _ => 0) H
    ¬ D.enabled M t.1 t.2 :=
  D.stopped _ _ _ _ (by simp [remaining,Nat.mul_comm])

/-- Convert a count of actual switch placements at each reachable root into
the conditional input of the adaptive history theorem. No local probability
bound is assumed. Slots of distinct arms are disjoint as in Lemma 8. -/
theorem supply_of_placements {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (D : Installation I (Finset V) (P → V) S)
    {M L q s n d : ℕ} {c : ℝ} (good : S → (I → ℕ) → Prop)
    (fixed : S → I → Finset V) (slots : S → I → Finset P) (alphabet : S → P → Finset V)
    (large : 2 ≤ (n:ℝ)^s) (npos : 0 < n)
    (geometry : ∀ st u, good st u → D.enabled M st u →
      (D.roots st).card = d ∧ (D.localPool st).card ≤ d*n^s ∧
      (∀ a ∈ D.options st, D.code st a ⊆ D.localPool st) ∧
      (∀ a, D.code st a = arms (D.roots st) (fixed st) (slots st) a) ∧
      (∀ i, (alphabet st i).card ≤ n) ∧ D.options st ⊆ Fintype.piFinset (alphabet st) ∧
      (D.roots st : Set I).PairwiseDisjoint (slots st) ∧ (∀ i ∈ D.roots st, (slots st i).card = s) ∧
      (∀ a ∈ D.options st, ∀ i ∈ D.roots st, (fixed st i ∪ (slots st i).image a).card ≤ q) ∧
      c*(n:ℝ)^Fintype.card P ≤ (D.options st).card)
    (closed : ∀ st u, good st u → D.enabled M st u → ∀ H ⊆ batch u (D.localPool st) L,
      good (D.update st H (winner u (D.options st) (D.code st) L H)) (D.spend st u)) :
    D.Supply M L ((n:ℝ)^s)⁻¹ (c*Real.exp (-2*d)/(1+d*q:ℝ)^(d*s)) good := by
  refine ⟨fun st u hg he => (geometry st u hg he).2.2.1,?_,closed⟩
  intro st u hg he
  obtain ⟨card,cap,inside,req,domains,sub,dis,width,blocks,supply⟩ := geometry st u hg he
  have eq := funext req
  rw [eq] at inside ⊢
  rw [← card] at cap ⊢
  exact (trial (D.roots st) (fixed st) (slots st) (alphabet st) (D.options st) (D.options st)
    (D.localPool st) large npos cap inside domains sub (Finset.Subset.refl _) dis width blocks supply).2

end Installation
end DesignThresholds.ArmLists
