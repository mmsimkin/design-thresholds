module

public import DesignThresholds.DynamicPlan
public import DesignThresholds.PhysicalIssuance

@[expose] public section

/-! Counting the physical occurrences issued by an adaptive ordinary template. -/
noncomputable section
namespace DesignThresholds.Template.TopPlacement
open Finset
open scoped Classical

variable {n q h b : ℕ}
namespace DynamicPlan
variable (p : DynamicPlan q h b)

/-- A common ticket-degree constant for all ranks below the face rank. -/
def ticketCap : ℝ := (2*max 1 b:ℕ)*(∑ k∈range (h+1), p.cap k)

theorem ticketCap_ge {j : ℕ} (hj : j≤h) : (2*max 1 b:ℕ)*p.cap j≤p.ticketCap := by
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact single_le_sum (fun i _ => (p.capPos i).le) (mem_range.mpr (by omega))

/-- One constant for the initial issue and all lower-rank deletions. -/
def lowerPrice : ℝ := max p.ticketCap ((2*p.a:ℕ)*((h+1:ℕ)*p.lowerCap*(((b:ℝ)+1)*b)+p.ticketCap))

def retirementPrice : ℝ := ((2*p.a:ℕ):ℝ)*(2*max 1 b:ℕ)

end DynamicPlan

/-- Snapshots of one fixed abstract template and calibration. The local host
and all physical placements can change at each deletion. -/
structure Snapshot (p : DynamicPlan q h b) (original Y blocks : Finset (Site n)) (ε : ℝ) where
  X : Finset (Site n)
  forbidden : Finset (Site n)
  good : Site n→Prop
  state : DynamicState p original Y blocks X forbidden good ε

namespace Snapshot
variable {p : DynamicPlan q h b} {original Y blocks : Finset (Site n)} {ε : ℝ}
variable (s next : Snapshot p original Y blocks ε)

def used := eligible blocks (powersetCard (h+1)) original s.X

def renewed (drops retired : Finset (Site n)) :=
  issue (next.used \ s.state.survivors drops retired) next.state.absorbers.on next.state.absorbers.off

theorem initial_cost (rq:h+1≤q) (he : 0≤ε) :
    (s.state.tickets.card:ℝ)≤p.lowerPrice*ε*(n:ℝ)^(h+1) := by
  have z := ((s.state.current rq).2.2 ∅ (by simp)).2
  simp only [card_empty,empty_subset,filter_true,Nat.sub_zero] at z
  apply z.trans
  rw [←mul_assoc,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((p.ticketCap_ge (Nat.zero_le h)).trans (le_max_left ..)) he) (by positivity)

theorem renewal_cost (rq : h+1≤q) (he : 0≤ε) (drops retired : Finset (Site n))
    (sub : next.X⊆s.X) (ranks : ∀ C∈drops,C.card≤h) (faces : ∀ f∈retired,f.card=h+1) :
    ((s.renewed next drops retired).card:ℝ) ≤
      (∑ C∈drops, p.lowerPrice*ε*(n:ℝ)^(h+1-C.card)) + retired.card*p.retirementPrice := by
  let R := ((b:ℝ)+1)*b
  let G := p.ticketCap
  let A : ℝ := (2*p.a:ℕ)
  have posA : 0≤A := Nat.cast_nonneg _
  have kept : next.used⊆s.used := by
    intro t ht
    obtain ⟨tb,ok⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨tb,ok.trans sub⟩
  have low (C) (hc:C∈drops) := ((s.state.current rq).2.2 C (ranks C hc)).2
  have cost := reissue_cost p.lowerPos.le (show 0≤R by dsimp [R]; positivity) he (by omega : h≤q)
    (p.hierarchy.physical s.state.saved) s.used next.used drops retired kept s.state.allFaces
    s.state.absorbers.on s.state.absorbers.off next.state.absorbers.on next.state.absorbers.off s.state.tickets
    (fun _ ht => s.state.abstract.blocks_sub (mem_filter.mp ht).1)
    (fun T hs => (Nat.cast_le.mpr (degree_mono (filter_subset ..) T)).trans (s.state.ridgeBlocks T hs))
    s.state.ticket_mem s.state.absorbers.installed.active (G:=G)
    (fun C hc => (low C hc).trans (by
      rw [←mul_assoc,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (p.ticketCap_ge (ranks C hc)) he) (by positivity)))
    (fun f hf => (s.state.current rq).1.face_load f (faces f hf))
    (fun t ht => ⟨(next.state.absorbers.installed.width t ht).2.2,(next.state.absorbers.installed.width t ht).2.1⟩)
  apply cost.trans
  rw [mul_add,mul_sum]
  apply add_le_add
  · apply sum_le_sum
    intro C _
    calc
      _ = (A*((h+1:ℕ)*p.lowerCap*R+G))*ε*(n:ℝ)^(h+1-C.card) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) he) (by positivity)
  · dsimp [DynamicPlan.retirementPrice]
    linarith only [show (2*p.a:ℕ)*(retired.card*(2*max 1 b:ℕ):ℝ) = (retired.card:ℝ)*((2*p.a:ℕ)*(2*max 1 b:ℕ)) by ring]

/-- Formula (2) for every prefix of saved physical states, counted with
generation identifiers. Its hypotheses are only the local ranks and monotonicity
of the reserve. The bound is independent of all choices in the history. -/
theorem prefix_bound (states : ℕ→Snapshot p original Y blocks ε) (rq:h+1≤q) (he : 0≤ε)
    (drops retired : ℕ→Finset (Site n)) (k : ℕ) (shrink : ∀ j<k,(states (j+1)).X⊆(states j).X)
    (lower : ∀ j<k, ∀ C∈drops j,C.card≤h) (upper : ∀ j<k, ∀ f∈retired j,f.card=h+1) :
    let births := fun j => (states j).renewed (states (j+1)) (drops j) (retired j)
    ((states 0).state.tickets.card:ℝ)+(generations k births).card ≤
      p.lowerPrice*ε*(n:ℝ)^(h+1) + ∑ i∈range (h+1),
        ((∑ j∈range k, ((drops j).filter (fun C => C.card=i)).card : ℕ):ℝ) *
          (p.lowerPrice*ε*(n:ℝ)^(h+1-i)) +
      ((∑ j∈range k, (retired j).card : ℕ):ℝ)*p.retirementPrice :=
  prefix_generations k _ _ drops retired _ _ _ ((states 0).initial_cost rq he)
    (fun j hj C hc => Nat.lt_succ_of_le (lower j hj C hc))
    (fun j hj => (states j).renewal_cost _ rq he _ _ (shrink j hj) (lower j hj) (upper j hj))

end Snapshot
end DesignThresholds.Template.TopPlacement
