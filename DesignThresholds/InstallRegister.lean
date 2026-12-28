module

public import DesignThresholds.TicketGenerations
public import DesignThresholds.Cascade

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Installation attempts and their immutable historical switch witnesses. -/
noncomputable section
open Classical Finset
namespace DesignThresholds.Template.TopPlacement
variable {n q h b : ℕ} {p : DynamicPlan q h b} {original Y blocks : Finset (Site n)} {ε : ℝ}

abbrev GenerationOn (V : Type) := ℕ × (Finset V × Bool × Finset V)

def GenerationOn.roots {V : Type} [DecidableEq V] (r : ℕ) (i : GenerationOn V) := i.2.2.2.powersetCard r

def Generation.roots (r : ℕ) (i : Generation n) := i.2.2.2.powersetCard r

/-- Every attempted generation is recorded exactly once. Positive outcomes
store the installation witness. A negative outcome names its retired face. -/
structure Register (n : ℕ) (W : Type*) (V : Type := Fin n) where
  attempts : Finset (GenerationOn V)
  outcome : GenerationOn V → Option W
  victim : GenerationOn V → Finset V

namespace Register
variable {V : Type} [DecidableEq V] {W : Type*} (R : Register n W V)

def empty : Register n W V := ⟨∅,fun _ => none,fun _ => ∅⟩

def failed := R.attempts.filter (fun i => R.outcome i = none)

def failedFaces := R.failed.image R.victim

def uses (r : ℕ) (f : Finset V) := (R.attempts.filter (fun i => f ∈ GenerationOn.roots r i)).card

def installed (active : Finset (GenerationOn V)) :=
  active.filter (fun i => i∈R.attempts ∧ (R.outcome i).isSome)

def pending (active : Finset (GenerationOn V)) := active \ R.installed active

def Ready (active : Finset (GenerationOn V)) := Disjoint active R.failed

/-- A current pending ticket has never previously been tried, including when
some successful witnesses have been cancelled. -/
theorem pending_fresh {active : Finset (GenerationOn V)} (ready : R.Ready active)
    {i : GenerationOn V} (unused : i∈R.pending active) : i∉R.attempts := by
  intro tried
  obtain ⟨live,notInstalled⟩ := mem_sdiff.mp unused
  cases o : R.outcome i with
  | none => exact disjoint_left.mp ready live (mem_filter.mpr ⟨tried,o⟩)
  | some v => exact notInstalled (mem_filter.mpr ⟨live,tried,by simp [o]⟩)

def record (i : GenerationOn V) (result : Option W) (face : Finset V) : Register n W V where
  attempts := insert i R.attempts
  outcome := Function.update R.outcome i result
  victim := Function.update R.victim i face

theorem old_witness {i j : GenerationOn V} (result : Option W) (f : Finset V) (ne : j ≠ i) :
    (R.record i result f).outcome j = R.outcome j := Function.update_of_ne ne ..

theorem failed_record {i : GenerationOn V} (fresh : i ∉ R.attempts) (result : Option W) (f : Finset V) :
    (R.record i result f).failed = (if result.isNone then insert i R.failed else R.failed) := by
  ext j
  by_cases eq : j=i
  · subst j; cases result <;> simp [record,failed,fresh]
  · cases result <;> simp [record,failed,eq,Function.update_of_ne]

theorem failure_count {i : GenerationOn V} (fresh : i ∉ R.attempts) (result : Option W) (f : Finset V) :
    (R.record i result f).failed.card = R.failed.card + (if result.isNone then 1 else 0) := by
  rw [R.failed_record fresh]
  have miss : i∉R.failed := fun hi => fresh (mem_filter.mp hi).1
  cases result <;> simp [miss]

theorem failure_carry {i : GenerationOn V} (fresh : i ∉ R.attempts) (result : Option W) (f : Finset V) :
    R.failedFaces ⊆ (R.record i result f).failedFaces := by
  rintro v hv
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
  have ne : a ≠ i := fun h => fresh (h ▸ (mem_filter.mp ha).1)
  apply mem_image.mpr
  refine ⟨a,?_,Function.update_of_ne ne ..⟩
  rw [R.failed_record fresh]
  split <;> simp [ha]

/-- Per-face counters advance exactly once at every root face of this
generation on both successful and failed attempts. -/
theorem uses_record_on {i : GenerationOn V} (fresh : i ∉ R.attempts) (result : Option W) (v f : Finset V) (r : ℕ) :
    (R.record i result v).uses r f = if f∈GenerationOn.roots r i then R.uses r f+1 else R.uses r f := by
  have miss : i ∉ R.attempts.filter (fun j => f∈GenerationOn.roots r j) := fun h => fresh (mem_filter.mp h).1
  by_cases root : f∈GenerationOn.roots r i <;> simp [record,uses,Finset.filter_insert,root,miss]

/-- Immediately effective retirements, with the failing face added at most
once. The exhaustion test uses the updated counter, before any repair. -/
def retireNow (r M : ℕ) (i : GenerationOn V) (result : Option W) (v : Finset V) :=
  ((GenerationOn.roots r i).filter (fun f => M ≤ (R.record i result v).uses r f)) ∪
    (if result.isNone then {v} else ∅)

theorem retire_reason {r M : ℕ} {i : GenerationOn V} (result : Option W) (v : Finset V)
    {f : Finset V} (retired : f∈R.retireNow r M i result v) :
    f∈(R.record i result v).failedFaces ∨ M≤(R.record i result v).uses r f := by
  rcases mem_union.mp retired with spent | fail
  · exact Or.inr (mem_filter.mp spent).2
  · cases result with
    | some w => simp at fail
    | none =>
      have eq : f=v := by simpa using fail
      rw [eq]
      apply Or.inl
      apply mem_image.mpr
      exact ⟨i,mem_filter.mpr ⟨mem_insert_self ..,Function.update_self ..⟩,Function.update_self ..⟩

theorem victim_retired (r M : ℕ) (i : GenerationOn V) (v : Finset V) : v∈R.retireNow r M i none v :=
  mem_union_right _ (by simp)

theorem retire_faces {i : GenerationOn V} {r M : ℕ} (result : Option W) (v : Finset V)
    (valid : result=none → v∈GenerationOn.roots r i) : R.retireNow r M i result v ⊆ GenerationOn.roots r i := by
  intro f hf
  rcases mem_union.mp hf with hx | hx
  · exact (mem_filter.mp hx).1
  · cases result with
    | some w => simp at hx
    | none => simpa using (show f=v by simpa using hx) ▸ valid rfl

end Register

namespace Register
variable {W : Type*} (R : Register n W)

/-- Ordinary specialization with the ordinary physical root notation. -/
theorem uses_record {i : Generation n} (fresh : i∉R.attempts) (result : Option W) (v f : Site n) (r : ℕ) :
    (R.record i result v).uses r f = if f∈i.roots r then R.uses r f+1 else R.uses r f :=
  R.uses_record_on fresh result v f r

/-- The same historical log can immediately be reused after a batch. A
surviving failed generation would contain its retired face. No new generation
has an old historical ID. -/
theorem ready_after {s : Snapshot p original Y blocks ε} {k : ℕ} (G : s.Tagged k)
    (d : Snapshot.Batch s) (large : p.order≤n) (pos : 0<ε) (small : ε≤p.tolerance)
    (scale : 1≤ε*n) (rq : h+1≤q) (ready : R.Ready G.ids)
    (age : ∀ i∈R.attempts, i.1≤k)
    {i : Generation n} (live : i∈G.ids) (fresh : i∉R.attempts)
    (result : Option W) (v : Site n) (cost : result=none → v∈i.roots (h+1) ∧ v∈d.retired) :
    (R.record i result v).Ready (G.repair d large pos small scale).ids := by
  apply disjoint_left.mpr
  intro j hj fail
  rw [R.failed_record fresh] at fail
  have prior (f : j∈R.failed) : False := by
    have old := age j (mem_filter.mp f).1
    exact disjoint_left.mp ready ((G.old_iff d large pos small scale old).mp hj).1 f
  cases result with
  | some w => exact prior fail
  | none =>
    rcases mem_insert.mp fail with rfl | f
    · have hit := cost rfl
      exact Snapshot.Tagged.retired_invalid d large pos small scale rq hit.1 hit.2
        ((G.repair d large pos small scale).ticket_mem hj)
    · exact prior f

end Register
end DesignThresholds.Template.TopPlacement
