module

public import DesignThresholds.InstallRegister
public import DesignThresholds.ArmBudget

@[expose] public section

/-! Issuance, retirement and attempt counts for the evolving ordinary
template. Each lower-dimensional deletion is charged once at its real rank. -/
noncomputable section
open Classical Finset
namespace DesignThresholds.Template.TopPlacement
variable {n q h b : ℕ} {p : DynamicPlan q h b} {original Y blocks : Finset (Site n)} {ε : ℝ}

def DynamicPlan.charge (p : DynamicPlan q h b) (n : ℕ) (ε : ℝ) (C : Site n) :=
  p.lowerPrice*ε*(n:ℝ)^(h+1-C.card)

namespace Snapshot

/-- Physical saved generation IDs, attempt outcomes and all issuance charges
up to this point. A final failed attempt can be recorded before a batch is
repairable, allowing the stopped-prefix estimate. -/
structure Account (s : Snapshot p original Y blocks ε) (k M : ℕ) (W : Type*) where
  gen : s.Tagged k
  log : Register n W
  issued : Finset (Generation n)
  live_issued : gen.ids ⊆ issued
  tried_issued : log.attempts ⊆ issued
  age : ∀ i∈issued, i.1≤k
  rank : ∀ i∈log.attempts, i.2.2.2.card=q
  lower : Finset (Site n)
  lower_rank : ∀ C∈lower, C.card≤h
  retired : Finset (Site n)
  removed : retired ⊆ s.forbidden
  reasons : ∀ f∈retired, f∈log.failedFaces ∨ M≤log.uses (h+1) f
  cost : (issued.card:ℝ) ≤ p.lowerPrice*ε*(n:ℝ)^(h+1) +
    (∑ C∈lower, p.charge n ε C) + retired.card*p.retirementPrice

namespace Account
variable {s : Snapshot p original Y blocks ε} {k M : ℕ} {W : Type*}

def initial (s : Snapshot p original Y blocks ε) (rq : h+1≤q) (ep : 0≤ε) :
    Account s 0 M W where
  gen := s.initial
  log := Register.empty
  issued := s.initial.ids
  live_issued := Subset.rfl
  tried_issued := empty_subset _
  age := s.initial.age
  rank := by simp [Register.empty]
  lower := ∅
  lower_rank := by simp
  retired := ∅
  removed := empty_subset _
  reasons := by simp
  cost := by simpa [Snapshot.initial,card_image_of_injective _ (Prod.mk_right_injective 0)]
      using s.initial_cost rq ep

variable (a : Account s k M W)

/-- Record the attempted generation before performing any new deletion.
Every previously valid retirement reason remains valid. -/
def note (rq : h+1≤q) {i : Generation n} (live : i∈a.gen.ids) (unused : i∉a.log.attempts)
    (result : Option W) (v : Site n) : Account s k M W where
  gen := a.gen
  log := a.log.record i result v
  issued := a.issued
  live_issued := a.live_issued
  tried_issued := insert_subset (a.live_issued live) a.tried_issued
  age := a.age
  rank := by
    intro j hj
    rcases mem_insert.mp hj with rfl|old
    · exact (s.state.current rq).1.uniform j.2 (a.gen.ticket_mem live)
    · exact a.rank j old
  lower := a.lower
  lower_rank := a.lower_rank
  retired := a.retired
  removed := a.removed
  reasons := by
    intro f hf
    rcases a.reasons f hf with fail|spent
    · exact Or.inl (a.log.failure_carry unused result v fail)
    · apply Or.inr
      rw [a.log.uses_record unused]
      split <;> omega
  cost := a.cost

/-- Apply a real §4 saved-state repair. Only this batch's newly created
physical tickets are added to the issued-ID set. -/
def repair (d : Batch s) (large : p.order≤n) (pos : 0<ε) (small : ε≤p.tolerance) (scale : 1≤ε*n)
    (rq : h+1≤q) (dl : Disjoint a.lower d.drops) (dt : Disjoint a.retired d.retired)
    (reasons : ∀ f∈d.retired, f∈a.log.failedFaces ∨ M≤a.log.uses (h+1) f) :
    Account (d.advance large pos small scale) (k+1) M W where
  gen := a.gen.repair d large pos small scale
  log := a.log
  issued := a.issued ∪ (Tagged.births d large pos small scale).image (Prod.mk (k+1))
  live_issued := union_subset_union ((filter_subset ..).trans a.live_issued) Subset.rfl
  tried_issued := a.tried_issued.trans subset_union_left
  age := by
    intro i hi
    rcases mem_union.mp hi with old|born
    · exact (a.age i old).trans (Nat.le_succ _)
    · obtain ⟨_,_,rfl⟩ := mem_image.mp born
      exact le_rfl
  rank := a.rank
  lower := a.lower∪d.drops
  lower_rank := by
    intro C hc
    exact (mem_union.mp hc).elim (a.lower_rank C) (fun hx => (d.ranks C hx).2)
  retired := a.retired∪d.retired
  removed := union_subset_union a.removed Subset.rfl
  reasons := by intro f hf; exact (mem_union.mp hf).elim (a.reasons f) (reasons f)
  cost := by
    let next := d.advance large pos small scale
    let born := Tagged.births d large pos small scale
    have renew := s.renewal_cost next rq pos.le d.drops d.retired (filter_subset ..)
      (fun C hc => (d.ranks C hc).2) d.faces
    change (born.card:ℝ) ≤ (∑ C ∈ d.drops, p.charge n ε C)+d.retired.card*p.retirementPrice at renew
    have card := (Nat.cast_le.mpr (card_union_le a.issued (born.image (Prod.mk (k+1)))) :
      ((a.issued∪born.image (Prod.mk (k+1))).card:ℝ)≤↑(a.issued.card+(born.image (Prod.mk (k+1))).card))
    rw [card_image_of_injective _ (Prod.mk_right_injective _),Nat.cast_add] at card
    rw [sum_union dl,card_union_of_disjoint dt,Nat.cast_add]
    linarith only [card,a.cost,renew]

/-- The batch's retired faces are computed from the newly incremented
counters and (on failure) its single physical witness face. Old retirements
cannot be charged twice: the current root avoids s.forbidden. -/
theorem retire_fresh (rq : h+1≤q) {i : Generation n} (live : i∈a.gen.ids)
    (result : Option W) (v : Site n) (valid : result=none → v∈i.roots (h+1)) :
    Disjoint a.retired (a.log.retireNow (h+1) M i result v) := by
  apply disjoint_left.mpr
  intro f old now
  exact s.ticket_allowed rq (a.gen.ticket_mem live) (a.log.retire_faces result v valid now) (a.removed old)

/-- A single installation and subsequent closure/repair. The only additional
hypothesis on the lower sets is that the closure really adds new deletions. -/
def install (rq : h+1≤q) (ready : a.log.Ready a.gen.ids) {i : Generation n} (pending : i∈a.log.pending a.gen.ids)
    (result : Option W) (v : Site n) (valid : result=none → v∈i.roots (h+1)) (d : Batch s)
    (large : p.order≤n) (pos : 0<ε) (small : ε≤p.tolerance) (scale : 1≤ε*n)
    (lowerFresh : Disjoint a.lower d.drops) (upper : d.retired = a.log.retireNow (h+1) M i result v) :
    Account (d.advance large pos small scale) (k+1) M W :=
  (a.note rq (mem_sdiff.mp pending).1 (a.log.pending_fresh ready pending) result v).repair d large pos small scale rq
    lowerFresh (upper ▸ a.retire_fresh rq (mem_sdiff.mp pending).1 result v valid)
    (fun _ hf => a.log.retire_reason result v (upper ▸ hf))

/-- The output of an installation can be used for the next draw. Historical
successes at cancelled sites and their full attempt charges remain in the log. -/
theorem install_ready (rq : h+1≤q) (ready : a.log.Ready a.gen.ids) {i : Generation n}
    (pending : i∈a.log.pending a.gen.ids) (result : Option W) (v : Site n)
    (valid : result=none → v∈i.roots (h+1)) (d : Batch s)
    (large : p.order≤n) (pos : 0<ε) (small : ε≤p.tolerance) (scale : 1≤ε*n)
    (lowerFresh : Disjoint a.lower d.drops) (upper : d.retired = a.log.retireNow (h+1) M i result v) :
    let next := a.install rq ready pending result v valid d large pos small scale lowerFresh upper
    next.log.Ready next.gen.ids := by
  apply a.log.ready_after a.gen d large pos small scale rq ready
    (fun j hj => a.age j (a.tried_issued hj)) (mem_sdiff.mp pending).1 (a.log.pending_fresh ready pending)
  intro fail
  subst result
  exact ⟨valid rfl,upper ▸ a.log.victim_retired _ _ _ _⟩

private theorem price_nonneg : 0 ≤ p.lowerPrice := by
  apply (show 0≤p.ticketCap from mul_nonneg (Nat.cast_nonneg _)
    (sum_nonneg fun i _ => (p.capPos i).le)).trans (le_max_left ..)

/-- The lower edits in this actual account are distinct subsets of Fin n.
Their sum over each rank is at most one copy of the initial n^r charge. -/
theorem lower_cost (ep : 0≤ε) :
    (∑ C∈a.lower,p.charge n ε C) ≤ (h+1:ℕ)*(p.lowerPrice*ε*(n:ℝ)^(h+1)) := by
  rw [← sum_fiberwise_of_maps_to (t:=range (h+1)) (g:=Finset.card)
    (fun C hc => mem_range.mpr (Nat.lt_succ_of_le (a.lower_rank C hc))) (fun C => p.charge n ε C)]
  calc
    _ ≤ ∑ _j ∈ range (h+1), p.lowerPrice*ε*(n:ℝ)^(h+1) := by
      apply sum_le_sum
      intro j hj
      let level := a.lower.filter (fun C => C.card=j)
      have sub : level⊆ordinary n j := fun _ hc => mem_ordinary.mpr (mem_filter.mp hc).2
      have card : (level.card:ℝ)≤(n:ℝ)^j := by
        have bound := card_le_card sub
        rw [card_ordinary] at bound
        exact_mod_cast bound.trans (Nat.choose_le_pow n j)
      have eq (C : Site n) (hc : C ∈ level) : p.charge n ε C = p.lowerPrice*ε*(n:ℝ)^(h+1-j) := by
        rw [DynamicPlan.charge,(mem_filter.mp hc).2]
      rw [sum_congr rfl eq,sum_const,nsmul_eq_mul]
      have non : 0≤p.lowerPrice*ε*(n:ℝ)^(h+1-j) :=
        mul_nonneg (mul_nonneg price_nonneg ep) (by positivity)
      apply (mul_le_mul_of_nonneg_right card non).trans_eq
      calc (n:ℝ)^j*(p.lowerPrice*ε*(n:ℝ)^(h+1-j)) = p.lowerPrice*ε*((n:ℝ)^j*(n:ℝ)^(h+1-j)) := by ring
           _ = _ := by rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt (mem_range.mp hj))]
    _ = _ := by simp

/-- Retirement and distinct-attempt estimates at any physical prefix. The
last attempt may have been recorded before its closure could be repaired. -/
theorem attempt_budget (ep : 0≤ε) (positive : 0<M)
    (limit : 2*p.retirementPrice*(q.choose (h+1))≤M) :
    (a.retired.card:ℝ) ≤ a.log.failed.card + a.log.attempts.card*(q.choose (h+1):ℝ)/M ∧
    (a.log.attempts.card:ℝ) ≤ 2*(((h+2:ℕ):ℝ)*(p.lowerPrice*ε*(n:ℝ)^(h+1))+
      p.retirementPrice*a.log.failed.card) := by
  let d := (q.choose (h+1):ℝ)
  have mpos : 0<(M:ℝ) := by exact_mod_cast positive
  have width (i : Generation n) (hi : i∈a.log.attempts) : ((i.roots (h+1)).card:ℝ) ≤ d := by
    rw [Generation.roots,card_powersetCard,a.rank i hi]
  have charges (f : Site n) (hf : f∈a.retired) :
      f∈a.log.failed.image a.log.victim ∨ (M:ℝ)≤((a.log.attempts.filter (f∈Generation.roots (h+1) ·)).card:ℝ) := by
    rcases a.reasons f hf with old|spent
    · exact Or.inl old
    · exact Or.inr (Nat.cast_le.mpr spent)
  refine ⟨Cascade.retirement_charge a.log.attempts a.log.failed (Generation.roots (h+1)) a.log.victim a.retired
    mpos width charges,?_⟩
  have price : 0≤p.retirementPrice := by dsimp [DynamicPlan.retirementPrice]; positivity
  apply Cascade.attempt_bound a.log.attempts a.log.failed (Generation.roots (h+1)) a.log.victim a.retired
    a.issued id mpos price width charges (fun _ h => a.tried_issued h) Function.injective_id.injOn _ limit
  have lower := a.lower_cost ep
  push_cast at lower ⊢
  linarith only [a.cost,lower]

end Account
end Snapshot
end DesignThresholds.Template.TopPlacement
