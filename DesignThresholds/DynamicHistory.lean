module

public import DesignThresholds.DynamicAccounting
public import DesignThresholds.DynamicRepair
public import DesignThresholds.DynamicStart

@[expose] public section

/-! An ordinary physical template maintained through an arbitrary history
of admissible deletion batches. All parameters are calibrated at initialization. -/
noncomputable section
namespace DesignThresholds.Template.TopPlacement.Snapshot
open Signed Finset
open scoped Classical
variable {n q h b : ℕ} {p : DynamicPlan q h b} {original Y blocks : Finset (Site n)} {ε : ℝ}

/-- The post-deletion hypotheses at a single repair. -/
structure Batch (s : (Snapshot p original Y blocks ε)) where
  drops : Finset (Site n)
  retired : Finset (Site n)
  ranks : ∀ C∈drops, 0<C.card ∧ C.card≤h
  faces : ∀ f∈retired, f.card=h+1
  missing : ∀ C : Site n, C.card<h → goodAfter s.good drops C →
    ((univ.filter (fun x => x∉C ∧ ¬goodAfter s.good drops (insert x C))).card:ℝ)≤p.tolerance*n
  avoid : ∀ C : Site n, C.card=h → goodAfter s.good drops C →
    (degree (s.forbidden∪retired) C:ℝ)≤p.tolerance*n

namespace Batch
variable {s : (Snapshot p original Y blocks ε)} (d : Batch s)
variable (large : p.order≤n) (pos : 0<ε) (small : ε≤p.tolerance) (scale : 1≤ε*n)

include large pos small scale in
theorem possible :
    ∃ after : DynamicState p original Y blocks (survivedX s.X d.drops d.retired)
        (s.forbidden∪d.retired) (goodAfter s.good d.drops) ε,
      (∀ t∈s.state.survivors d.drops d.retired,
        after.absorbers.off t=s.state.absorbers.off t ∧ after.absorbers.on t=s.state.absorbers.on t ∧
        after.absorbers.extra t=s.state.absorbers.extra t) ∧
      ∀ t∉batchHits s.state.P h s.used s.state.allFaces d.drops d.retired,
        ∀ bit Q, (t,bit,Q)∈after.tickets ↔ (t,bit,Q)∈s.state.tickets := by
  obtain ⟨next,a,_,t⟩ := s.state.repair large pos small scale d.drops d.retired
    (fun C hc => card_pos.mp (d.ranks C hc).1) p.tolerance (le_refl _) d.missing d.avoid
  exact ⟨next,a,t⟩

def advance : (Snapshot p original Y blocks ε) := ⟨survivedX s.X d.drops d.retired,s.forbidden∪d.retired,goodAfter s.good d.drops,(d.possible large pos small scale).choose⟩

theorem preserve :
    let next := d.advance large pos small scale
    (∀ t∈s.state.survivors d.drops d.retired,
      next.state.absorbers.off t=s.state.absorbers.off t ∧ next.state.absorbers.on t=s.state.absorbers.on t ∧
      next.state.absorbers.extra t=s.state.absorbers.extra t) ∧
    ∀ t∉batchHits s.state.P h s.used s.state.allFaces d.drops d.retired,
      ∀ bit Q, (t,bit,Q)∈next.state.tickets ↔ (t,bit,Q)∈s.state.tickets :=
  (d.possible large pos small scale).choose_spec

/-- A ticket of the repaired state is either newly issued or it survives
literally at its old site, with its physical block and state bit unchanged. -/
theorem issuance (bit : Bool) (t Q : Site n) :
    let next := d.advance large pos small scale
    (t,bit,Q)∈next.state.tickets ↔
      (t,bit,Q)∈s.renewed next d.drops d.retired ∨
        t∈s.state.survivors d.drops d.retired ∧ (t,bit,Q)∈s.state.tickets := by
  let next := d.advance large pos small scale
  by_cases spare : t∈s.state.survivors d.drops d.retired
  · have notHit := (mem_sdiff.mp spare).2
    have eq := (d.preserve large pos small scale).2 t notHit bit Q
    simpa [renewed,mem_issue,spare] using eq
  · simp only [renewed,mem_issue,mem_sdiff,spare,not_false_eq_true,and_true,false_and,or_false]
    exact next.state.ticket_mem t bit Q

end Batch

/-- The policy can see the entire sequence of previously serviced states.
An absent batch stops or pauses the service. -/
def history (large : p.order≤n) (pos : 0<ε) (small : ε≤p.tolerance) (scale : 1≤ε*n) (start : (Snapshot p original Y blocks ε))
    (policy : List (Snapshot p original Y blocks ε) → (s : (Snapshot p original Y blocks ε)) → Option (Batch s)) : ℕ → List (Snapshot p original Y blocks ε) × (Snapshot p original Y blocks ε)
  | 0 => ([],start)
  | k+1 =>
    let ⟨past,s⟩ := history large pos small scale start policy k
    (s::past,(policy past s).elim s (fun d => d.advance large pos small scale))

/-- The maintenance theorem (2) on the actual placements after each prefix,
including adaptive updates and rank one. A resumed service uses the same calibration. -/
theorem adaptive_issuance (large : p.order≤n) (pos : 0<ε) (small : ε≤p.tolerance) (scale : 1≤ε*n)
    (rq : h+1≤q) (start : (Snapshot p original Y blocks ε)) (policy : List (Snapshot p original Y blocks ε) → (s : (Snapshot p original Y blocks ε)) → Option (Batch s)) (k : ℕ) :
    let run := history large pos small scale start policy
    let pick := fun j => policy (run j).1 (run j).2
    let drops := fun j => (pick j).elim ∅ Batch.drops
    let retired := fun j => (pick j).elim ∅ Batch.retired
    let births := fun j => (pick j).elim ∅ (fun d => (run j).2.renewed (run (j+1)).2 d.drops d.retired)
    (start.state.tickets.card:ℝ)+(generations k births).card ≤
      p.lowerPrice*ε*(n:ℝ)^(h+1) + ∑ i∈range (h+1),
        ((∑ j∈range k, ((drops j).filter (fun C => C.card=i)).card : ℕ):ℝ) *
          (p.lowerPrice*ε*(n:ℝ)^(h+1-i)) +
      ((∑ j∈range k, (retired j).card : ℕ):ℝ)*p.retirementPrice := by
  let run := history large pos small scale start policy
  let pick := fun j => policy (run j).1 (run j).2
  let drops := fun j => (pick j).elim ∅ Batch.drops
  let retired := fun j => (pick j).elim ∅ Batch.retired
  let births := fun j => (pick j).elim ∅ (fun d => (run j).2.renewed (run (j+1)).2 d.drops d.retired)
  apply prefix_generations k start.state.tickets births drops retired p.lowerPrice p.retirementPrice ε
    (start.initial_cost rq pos.le)
  · intro j _ C hc
    cases eq : pick j with
    | none => simp [drops,eq] at hc
    | some d => exact Nat.lt_succ_of_le (d.ranks C (by simpa [drops,eq] using hc)).2
  · intro j _
    have next : (run (j+1)).2=(pick j).elim (run j).2 (fun d => d.advance large pos small scale) := rfl
    cases eq : pick j with
    | none => simp [births,drops,retired,eq]
    | some d =>
      simp only [births,drops,retired,eq,Option.elim_some]
      apply renewal_cost _ _ rq pos.le _ _ _ (fun C hC => (d.ranks C hC).2) d.faces
      rw [next,eq]
      exact filter_subset ..

end DesignThresholds.Template.TopPlacement.Snapshot
