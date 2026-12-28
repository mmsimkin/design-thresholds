module

public import DesignThresholds.ArmLists
public import DesignThresholds.PivotSample

@[expose] public section

/-! The physical array of arm lists. A bit is indexed by its trial number,
its root and physical block, and the per-root bundle number. -/
noncomputable section
open Classical
namespace DesignThresholds.ArmLists
open Bernoulli

variable {I B X : Type*} [DecidableEq I] [DecidableEq B]

abbrev Bit (I B : Type*) := ℕ × (I × B) × ℕ

def stamp (cursor : I → ℕ) (l : ℕ) : I × B ↪ Bit I B :=
  ⟨fun e => (l,e,cursor e.1),fun _ _ h => congrArg (fun b => b.2.1) h⟩

def batch (cursor : I → ℕ) (Q : Finset (I × B)) (L : ℕ) : Finset (Bit I B) :=
  (Finset.range L).biUnion (fun l => Q.map (stamp cursor l))

theorem mem_batch {cursor : I → ℕ} {Q : Finset (I × B)} {L l k : ℕ} {e : I × B} :
    (l,e,k) ∈ batch cursor Q L ↔ l < L ∧ e ∈ Q ∧ k = cursor e.1 := by
  have act (a : ℕ) (x : I × B) : stamp cursor a x = (a,x,cursor x.1) := rfl
  simp [batch,act,Finset.mem_map,Prod.ext_iff,eq_comm]

/-- The exact local product on L distinct rows. The same test may inspect
the complete restriction of each row, using its own local physical indices. -/
theorem batch_failure (cursor : I → ℕ) (Q : Finset (I × B)) (L : ℕ) (p : ℝ)
    (bad : Finset (I × B) → Prop) :
    prob (batch cursor Q L) p (fun H => ∀ l < L, bad (Q.filter (fun e => stamp cursor l e ∈ H))) =
      (prob Q p bad)^L := by
  induction L with
  | zero => simp [batch,prob,weight]
  | succ L ih =>
    let row := Q.map (stamp cursor L)
    have split : batch cursor Q (L+1) = row ∪ batch cursor Q L := by
      simp [batch,Finset.range_add_one,row]
    have dis : Disjoint row (batch cursor Q L) := by
      apply Finset.disjoint_left.mpr
      intro b hb
      obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hb
      exact fun h => (Nat.lt_irrefl L) (mem_batch.mp h).1
    rw [split,← expect_indicator,expect_union _ _ dis,expect_map]
    have atF (F : Finset (I × B)) (hf : F ⊆ Q) :
        expect (batch cursor Q L) p (fun K => if ∀ l < L+1,
          bad (Q.filter (fun e => stamp cursor l e ∈ F.map (stamp cursor L) ∪ K)) then (1:ℝ) else 0) =
          (if bad F then 1 else 0)*prob (batch cursor Q L) p
            (fun H => ∀ l < L, bad (Q.filter (fun e => stamp cursor l e ∈ H))) := by
      rw [← expect_indicator,← expect_const_mul]
      apply expect_congr
      intro K hK
      have old (l) (hl : l < L) : Q.filter (fun e => stamp cursor l e ∈ F.map (stamp cursor L) ∪ K) =
          Q.filter (fun e => stamp cursor l e ∈ K) := by
        apply Finset.filter_congr
        intro e _
        have no : stamp cursor l e ∉ F.map (stamp cursor L) := by
          rintro h
          obtain ⟨a,ha,eq⟩ := Finset.mem_map.mp h
          have t : L=l := congrArg Prod.fst eq
          omega
        simp [no]
      have current : Q.filter (fun e => stamp cursor L e ∈ F.map (stamp cursor L) ∪ K) = F := by
        ext e
        have no : stamp cursor L e ∉ K := fun h => (Nat.lt_irrefl L) (mem_batch.mp (hK h)).1
        simp only [Finset.mem_filter,Finset.mem_union,Finset.mem_map',no,or_false,and_iff_right_iff_imp]
        exact fun h => hf h
      have eq : (∀ l < L+1, bad (Q.filter (fun e => stamp cursor l e ∈ F.map (stamp cursor L) ∪ K))) ↔
          bad F ∧ ∀ l < L, bad (Q.filter (fun e => stamp cursor l e ∈ K)) := by
        constructor
        · intro h
          exact ⟨current ▸ h L (Nat.lt_succ_self _),fun l hl => old l hl ▸ h l (by omega)⟩
        · rintro ⟨hc,h⟩ l hl
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with prior | rfl
          · rw [old l prior]; exact h l prior
          · rw [current]; exact hc
      rw [if_congr eq rfl rfl]
      split_ifs <;> simp_all
    rw [expect_congr p atF,expect_mul_const,expect_indicator,ih,pow_succ,mul_comm]

/-- Read the first successful list index, and choose an available placement
requiring only blocks in that list. An unsuccessful sequence returns none. -/
def winner (cursor : I → ℕ) (A : Finset X) (code : X → Finset (I × B)) (L : ℕ)
    (H : Finset (Bit I B)) : Option (ℕ × X) :=
  let hit := (Finset.range L).filter fun l => ∃ x ∈ A, (code x).map (stamp cursor l) ⊆ H
  if h : hit.Nonempty then
    let j := hit.min' h
    some (j,Classical.choose (Finset.mem_filter.mp (hit.min'_mem h)).2)
  else none

theorem winner_none (cursor : I → ℕ) (A : Finset X) (code : X → Finset (I × B)) (L : ℕ)
    (H : Finset (Bit I B)) :
    winner cursor A code L H = none ↔ ∀ l < L, ¬ ∃ x ∈ A, (code x).map (stamp cursor l) ⊆ H := by
  dsimp only [winner]
  split <;> rename_i h
  · obtain ⟨j,hj⟩ := h
    simp only [Option.some_ne_none,false_iff,not_forall]
    exact ⟨j,by simpa using Finset.mem_filter.mp hj⟩
  · simpa [Finset.Nonempty,Finset.mem_filter] using h

theorem winner_some {cursor : I → ℕ} {A : Finset X} {code : X → Finset (I × B)} {L : ℕ}
    {H : Finset (Bit I B)} {l : ℕ} {a : X} (ok : winner cursor A code L H = some (l,a)) :
    l < L ∧ a ∈ A ∧ (code a).map (stamp cursor l) ⊆ H ∧
      ∀ j < l, ¬ ∃ x ∈ A, (code x).map (stamp cursor j) ⊆ H := by
  let hit := (Finset.range L).filter fun l => ∃ x ∈ A, (code x).map (stamp cursor l) ⊆ H
  change (if h : hit.Nonempty then some (hit.min' h,Classical.choose (Finset.mem_filter.mp (hit.min'_mem h)).2)
    else none) = _ at ok
  split at ok <;> rename_i h
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
    obtain ⟨hj,success⟩ := Finset.mem_filter.mp (hit.min'_mem h)
    obtain ⟨ha,sub⟩ := Classical.choose_spec success
    refine ⟨Finset.mem_range.mp hj,ha,sub,?_⟩
    rintro j early good
    have inHit : j ∈ hit := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (early.trans (Finset.mem_range.mp hj)),good⟩
    exact (not_lt_of_ge (hit.min'_le j inHit)) early
  · simp at ok

/-- Complete bundle failure, on the pre-generated physical coordinates. -/
theorem winner_failure (cursor : I → ℕ) (A : Finset X) (code : X → Finset (I × B))
    (Q : Finset (I × B)) (L : ℕ) {p c : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (inside : ∀ x ∈ A, code x ⊆ Q) (one : c ≤ prob Q p (fun H => ∃ x ∈ A, code x ⊆ H)) :
    prob (batch cursor Q L) p (fun H => winner cursor A code L H = none) ≤ Real.exp (-c*L) := by
  let bad := fun F => ¬ ∃ x ∈ A, code x ⊆ F
  have eq (H : Finset (Bit I B)) : (winner cursor A code L H = none) ↔
      ∀ l < L, bad (Q.filter (fun e => stamp cursor l e ∈ H)) := by
    rw [winner_none]
    apply forall_congr'
    intro l
    apply forall_congr'
    intro _
    apply not_congr
    apply exists_congr
    intro x
    apply and_congr_right
    intro hx
    constructor
    · intro h e he
      exact Finset.mem_filter.mpr ⟨inside x hx he,h (Finset.mem_map.mpr ⟨e,he,rfl⟩)⟩
    · intro h e he
      obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp he
      exact (Finset.mem_filter.mp (h hf)).2
  rw [Bernoulli.prob_congr p (fun H _ => eq H),batch_failure,mul_comm (-c),Real.exp_natCast_mul]
  apply pow_le_pow_left₀ _ _
  · exact Finset.sum_nonneg fun H _ => weight_nonneg hp hp'
  · rw [show prob Q p bad = 1-prob Q p (fun H => ∃ x ∈ A, code x ⊆ H) from prob_not ..]
    linarith only [one,Real.add_one_le_exp (-c)]

end DesignThresholds.ArmLists
