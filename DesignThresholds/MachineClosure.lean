module

public import DesignThresholds.SwitchMachine
public import DesignThresholds.ClosingOverload
public import DesignThresholds.ClosureRepair
public import DesignThresholds.TicketBudget

@[expose] public section

/-! The ordinary post-installation callback. The context stores the actual
lower records and all proposed retirements, including on a refused repair. -/
noncomputable section
namespace DesignThresholds.Switch.Machine
open Finset Cascade ReservePattern ReservePattern.OrdinaryDamage Template.TopPlacement Template.Signed
open scoped Classical
variable {q h n b M : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Zero A]

structure ClosingSetup (D : OrdinaryDamage q h n) (p : DynamicPlan q h b) where
  init : Finset (Site n)
  fixed : Finset (Site n)
  σ : ℝ
  κ : ℝ
  χ : ℝ
  η : ℝ
  base : ℝ
  cap : ∀ C : Site n,C.card=h → (degree fixed C:ℝ)≤base*n
  kn : 0≤κ
  scale : 1≤κ*n
  lower : ∀ C : Site n,extensionLoad init C≤κ*n+1
  lowRoom : (2:ℝ)^(h+1)*κ≤p.tolerance
  topRoom : base+χ≤p.tolerance

namespace ClosingSetup
variable {D : OrdinaryDamage q h n} {p : DynamicPlan q h b}
variable (z : ClosingSetup D p) (e : Data q h n A)
variable {original Y blocks : Finset (Site n)} {ε : ℝ}

abbrev Records (n : ℕ) := Finset (Site n) × Finset (Site n)
abbrev Fault (n : ℕ) := Option (Finset (Site n))
abbrev State (e : Data q h n A) (p : DynamicPlan q h b) (original Y blocks : Finset (Site n)) (ε : ℝ) (M : ℕ) :=
  e.State p original Y blocks ε M (Records n) (Fault n)
local notation "St" => State e p original Y blocks ε M
variable {e}

def proposed (st : St) (c : st.Choice) (out : Option (Visit q A n)) :=
  st.book.log.retireNow (h+1) M c.id (st.tagged out) (c.victim e.rq)

/-- For a running state the template and the accounting ledger agree with
the closure. For a refusal the archived records contain the actual empty
deletion. Both cases carry the same quantitative bounds. -/
structure Valid (st : St) : Prop where
  archive : Nonempty (Archive D z.κ z.χ z.η z.init st.context.2.1 st.context.2.2 (st.context.1.over z.σ))
  closed : (D.rule st.context.2.2 (st.context.1.over z.σ) z.κ z.χ z.η).closed st.context.2.1
  aligned : st.context.1.visits=st.visits
  count : st.visits.length ≤ st.book.log.attempts.card
  charge : (st.context.2.2.card:ℝ) ≤ st.book.log.failed.card+
    st.book.log.attempts.card*(q.choose (h+1):ℝ)/M
  sync : st.refused=none → st.snap.good=liveComplex h st.context.2.1 ∧
    st.snap.X=D.remaining st.context.2.1 st.context.2.2 ∧ st.snap.forbidden=z.fixed∪st.context.2.2 ∧
    st.book.lower⊆st.context.2.1 ∧ st.book.retired=st.context.2.2
  stopped : st.refused≠none → st.refused=some (some st.context.2.1) ∧ ∅∈st.context.2.1

/-- The post-history is fixed before this response is chosen. Each response
contains an actual run of the prioritized closure on the previous records. -/
structure Reply (st : St) (c : st.Choice) (out : Option (Visit q A n)) (after : e.History) where
  R : Finset (Site n)
  path : ∃ log,(D.rule (st.context.2.2∪proposed st c out) (after.over z.σ) z.κ z.χ z.η).Run st.context.2.1 log R
  archive : Nonempty (Archive D z.κ z.χ z.η z.init R (st.context.2.2∪proposed st c out) (after.over z.σ))
  closed : (D.rule (st.context.2.2∪proposed st c out) (after.over z.σ) z.κ z.χ z.η).closed R
  verdict : Finset (Site n) ⊕ st.Closed c e.rq out
  exactResult : match verdict with
    | .inl refused => refused=R ∧ ∅∈R
    | .inr done => R=st.context.2.1∪done.batch.drops ∧
      goodAfter st.snap.good done.batch.drops=liveComplex h R ∧
      survivedX st.snap.X done.batch.drops done.batch.retired=D.remaining R (st.context.2.2∪proposed st c out) ∧
      st.snap.forbidden∪done.batch.retired=z.fixed∪(st.context.2.2∪proposed st c out)

theorem can_reply (st : St) (v : z.Valid st) (c : st.Choice) (out : Option (Visit q A n))
    (after : e.History) (mono : ∀ S,st.context.1.over z.σ S → after.over z.σ S) :
    Nonempty (z.Reply st c out after) := by
  obtain ⟨good,res,ban,paid,_⟩ := v.sync c.running
  let added := proposed st c out
  have ranks (f : Site n) (hf : f∈added) : f.card=h+1 :=
    (mem_powersetCard.mp (st.book.log.retire_faces (st.tagged out) (c.victim e.rq)
      (fun _ => c.victim_mem e.rq) hf)).2
  obtain ⟨R,path,arc,closed,case⟩ := closed_batch_run v.archive.some st.snap z.fixed added st.book.lower
    (after.over z.σ) mono ranks paid good res ban z.cap z.kn z.scale z.lower z.lowRoom z.topRoom
  rcases case with empty|⟨batch,fresh,retires,Rok,well,Xok,Fok⟩
  · exact ⟨⟨R,path,arc,closed,.inl R,rfl,empty⟩⟩
  · exact ⟨⟨R,path,arc,closed,.inr ⟨batch,fresh,retires⟩,Rok,well,Xok,Fok⟩⟩

def callback : Closure e p original Y blocks ε M (Records n) (Fault n) := fun st c out after =>
  if live : Nonempty (z.Reply st c out after) then
    let answer := live.some
    ((answer.R,st.context.2.2∪proposed st c out),answer.verdict.map some id)
  else (st.context.2,.inl none)

theorem post_mono (s : e.History) (out : Option (Visit q A n)) (σ : ℝ) :
    ∀ S,s.over σ S → (postHistory e s out).over σ S := by
  cases out with
  | none => exact fun _ => id
  | some v =>
    by_cases cert : v.f∈options e s v.g
    · have step := post_some e s v cert
      exact s.over_mono _ step.2.2.1 step.2.2.2 σ
    · simp [postHistory,cert]

variable (large : p.order≤n) (pos : 0<ε) (small : ε≤p.tolerance) (scale : 1≤ε*n)

theorem reply_valid (st : St) (v : z.Valid st) (mp : 0<M) (c : st.Choice) (out : Option (Visit q A n))
    (after : e.History) (visits : after.visits=st.context.1.visits++out.toList)
    (a : z.Reply st c out after) :
    z.Valid (st.applyResult large pos small scale c out
      (after,(a.R,st.context.2.2∪proposed st c out)) (a.verdict.map some id)) := by
  obtain ⟨_,_,_,lower,ret⟩ := v.sync c.running
  have align : after.visits=st.visits++out.toList := visits.trans (by rw [v.aligned])
  have count : (st.visits++out.toList).length≤(insert c.id st.book.log.attempts).card := by
    rw [List.length_append,card_insert_of_notMem c.fresh]
    have old := v.count
    cases out <;> simp <;> omega
  have paid := st.book.proposed_charge e.rq mp c.live c.fresh (st.tagged out) (c.victim e.rq)
  rw [ret] at paid
  obtain ⟨R,path,archive,closed,verdict,info⟩ := a
  cases verdict with
  | inl refusal =>
    refine ⟨archive,closed,align,count,paid,?_,?_⟩
    · intro impossible
      cases impossible
    · intro _
      exact ⟨congrArg (some ∘ some) info.1,info.2⟩
  | inr d =>
    refine ⟨archive,closed,align,count,paid,?_,?_⟩
    · intro _
      obtain ⟨Rok,good,res,ban⟩ := info
      refine ⟨good,res,ban,?_,?_⟩
      · change st.book.lower∪d.batch.drops⊆R
        rw [Rok]; exact union_subset_union lower Subset.rfl
      · change st.book.retired∪d.batch.retired=st.context.2.2∪proposed st c out
        rw [ret,d.retires]; rfl
    · exact fun no => (no rfl).elim

theorem callback_valid (st : St) (v : z.Valid st) (mp : 0<M) (c : st.Choice) (out : Option (Visit q A n))
    (visits : (postHistory e st.context.1 out).visits=st.context.1.visits++out.toList) :
    let after := postHistory e st.context.1 out
    let data := z.callback st c out after
    z.Valid (st.applyResult large pos small scale c out (after,data.1) data.2) := by
  intro after data
  have reply := z.can_reply st v c out after (post_mono st.context.1 out z.σ)
  simpa only [data,callback,dite_eq_left reply] using z.reply_valid large pos small scale st v mp c out after visits reply.some

/-- Verification at the initial, already closed reserve before the first arm query. -/
theorem start_valid (snap : Snapshot p original Y blocks ε) (start : e.History) (noVisits : start.visits=[])
    (R : Finset (Site n)) (mp : 0<M) (ep : 0≤ε)
    (archive : Nonempty (Archive D z.κ z.χ z.η z.init R ∅ (start.over z.σ)))
    (closed : (D.rule ∅ (start.over z.σ) z.κ z.χ z.η).closed R)
    (well : snap.good=liveComplex h R) (res : snap.X=D.remaining R ∅) (ban : snap.forbidden=z.fixed) :
    z.Valid (Snapshot.Control.start snap (start,(R,∅)) e.rq ep mp) := by
  refine ⟨archive,closed,noVisits,by rfl,?_,?_,?_⟩
  · simp [Snapshot.Control.start,Snapshot.Account.initial,Register.empty]
  · exact fun _ => ⟨well,res,by change snap.forbidden=z.fixed∪∅; simpa using ban,empty_subset _,rfl⟩
  · exact fun no => (no rfl).elim

local notation "P" => (policy e (z.callback (original:=original) (Y:=Y) (blocks:=blocks) (ε:=ε) (M:=M)))
local notation "machine" => (Snapshot.Control.Policy.machine (P) large pos small scale)

/-- Every actual winning list and every failed list preserves the invariant.
This also supplies the closure hypothesis in the conditional switch supply. -/
theorem update_valid (st : St) (initial : z.Valid st) (mp : 0<M)
    (u : Site n→ℕ) (L : ℕ) (F : e.Bits) :
    z.Valid ((machine).update st F (ArmLists.winner u ((machine).options st) ((machine).code st) L F)) := by
  cases choice : st.choose with
  | none =>
    simpa only [Snapshot.Control.Policy.machine,Snapshot.Control.Policy.update,choice] using initial
  | some c =>
    let win := ArmLists.winner u ((P).options st c) ((P).code st c) L F
    let out := win.map (fun w => (P).witness st c w.2)
    have vis := post_visits e z.callback st c u L F
    have next := z.callback_valid large pos small scale st initial mp c out vis
    simpa only [Snapshot.Control.Policy.machine,Snapshot.Control.Policy.update,choice,Option.elim_some,policy,
      win,out] using next

theorem run_valid (st : St) (initial : z.Valid st) (mp : 0<M)
    (u : Site n→ℕ) (L j : ℕ) (H : e.Bits) : z.Valid (((machine).run M L j (st,u) H).1) := by
  induction j generalizing st u H with
  | zero => exact initial
  | succ j ih =>
    let exposure := (machine).exposure M L
    let F := H∩exposure.pool (st,u)
    let next := exposure.advance (st,u) F
    change z.Valid (((machine).run M L j next (H \ exposure.pool (st,u))).1)
    apply ih
    change z.Valid next.1
    by_cases live : (machine).enabled M st u
    · simpa only [next,exposure,ArmLists.Installation.exposure,ite_eq_left live] using
        z.update_valid large pos small scale st initial mp u L F
    · simpa only [next,exposure,ArmLists.Installation.exposure,ite_eq_right live] using initial

end ClosingSetup
end DesignThresholds.Switch.Machine
