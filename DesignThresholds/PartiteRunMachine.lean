module

public import DesignThresholds.PartiteRunResponse
public import DesignThresholds.PartiteRunStart

@[expose] public section

/-! The partite installation machine queries the selected pending
generation, records its real outcome, then repairs its closure. The
stopped constructor records the first excess in the failure budget. -/
noncomputable section
namespace DesignThresholds.Switch.Partite.Run.Setup
open Finset Shared ArmLists PartiteLift PartiteLift.Flat Template.TopPlacement
open scoped Classical
set_option synthInstance.maxSize 512
variable {q h n b M : ℕ} {A : Type} [Fintype A] [DecidableEq A] [Zero A]
variable {p : PlacementPlan q h b} {e : Data q (h+1) n A} {z : Setup p e M}

inductive Node (z : Setup p e M) where
  | active (s : z.Frame)
  | stopped (count : ℕ) (high : z.φ*(n:ℝ)^(h+1)<count)

namespace Node
def failures : z.Node→ℕ
  | .active s => s.book.log.failed.card
  | .stopped count _ => count

def history : z.Node→e.History
  | .active s => s.hist
  | .stopped .. => emptyHistory e

def Choice : z.Node→Type
  | .active s => ↥(s.book.log.pending s.tags.ids)
  | .stopped .. => Empty

def pick (s : z.Node) : Option s.Choice := if h : Nonempty s.Choice then some h.some else none

def root : (s : z.Node)→s.Choice→Root e s.history z.σ
  | .active s, i => s.root (mem_sdiff.mp i.prop).1
  | .stopped .., c => c.elim

def finish (protect : z.Protected) (s : z.Pending) : z.Node :=
  if fee : (s.book.log.failed.card:ℝ)≤z.φ*(n:ℝ)^(h+1) then .active (s.close protect fee).choose
  else .stopped s.book.log.failed.card (lt_of_not_ge fee)

theorem finish_count (protect : z.Protected) (s : z.Pending) :
    (finish protect s).failures=s.book.log.failed.card := by
  unfold finish
  split
  next fee=>change ((s.close protect fee).choose).book.log.failed.card=_;rw [(s.close protect fee).choose_spec.2.1]
  next=>rfl

theorem finish_active (protect : z.Protected) (s : z.Pending) {next : z.Frame}
    (eq : finish protect s=.active next) : next.book.log=s.book.log ∧ next.bits=s.bits := by
  unfold finish at eq
  split at eq
  next fee=>obtain rfl := Node.active.inj eq;exact (s.close protect fee).choose_spec.2
  next=>cases eq

def step (protect : z.Protected) : (s : z.Node)→(c : s.Choice)→ Option (↥(s.root c).options)→z.Node
  | .active s,i, some f => finish protect (s.queued i.prop (s.hit (mem_sdiff.mp i.prop).1 f))
  | .active s,i, none => finish protect (s.queued i.prop (s.miss i.val))
  | .stopped ..,c,_ => c.elim

def machinePolicy (z : Setup p e M) (protect : z.Protected) : Policy z.Node e z.σ :=
  ⟨history,Choice,pick,root,step protect⟩

theorem step_count (protect : z.Protected) (s : z.Frame) (i : (Node.active s).Choice)
    (win : Option (↥((Node.active s).root i).options)) :
    (step protect (.active s) i win).failures=s.book.log.failed.card+(if win.isNone then 1 else 0) := by
  have fresh := s.book.log.pending_fresh s.ready i.prop
  cases win with
  | none => exact (finish_count protect _).trans (s.book.log.failure_count fresh none (s.victim (mem_sdiff.mp i.prop).1))
  | some f =>
    let r := s.hit (mem_sdiff.mp i.prop).1 f
    exact (finish_count protect _).trans (s.book.log.failure_count fresh (s.registerResult r) (s.victim (mem_sdiff.mp i.prop).1))

theorem step_active (protect : z.Protected) (s : z.Frame) (i : (Node.active s).Choice)
    (win : Option (↥((Node.active s).root i).options)) {next : z.Frame} (eq : step protect (.active s) i win=.active next) :
    (∀f,next.book.log.uses (h+1) f=if f∈GenerationOn.roots (h+1) i.val then s.book.log.uses (h+1) f+1 else s.book.log.uses (h+1) f) ∧
    next.bits=s.bits∪win.elim ∅ (fun f=>((Node.active s).root i).code f.val) := by
  have fresh := s.book.log.pending_fresh s.ready i.prop
  cases win with
  | none =>
    have out := finish_active protect (s.queued i.prop (s.miss i.val)) eq
    refine ⟨fun f=>?_,out.2⟩
    rw [out.1];exact s.book.log.uses_record_on fresh _ _ _ _
  | some f =>
    have out := finish_active protect (s.queued i.prop (s.hit (mem_sdiff.mp i.prop).1 f)) eq
    refine ⟨fun g=>?_,out.2⟩
    rw [out.1];exact s.book.log.uses_record_on fresh _ _ _ _

end Node
end DesignThresholds.Switch.Partite.Run.Setup
