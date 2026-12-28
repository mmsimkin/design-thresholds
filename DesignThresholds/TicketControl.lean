module

public import DesignThresholds.InstallAccounting
public import DesignThresholds.VisitIndex

@[expose] public section

/-! The ordinary saved-ticket installation machine and its one closure call.
A refusal carries its certificate; it is distinct from successful completion
of all current tickets. Both outcomes stop further queries. -/
noncomputable section
open Classical Finset
namespace DesignThresholds.Template.TopPlacement
variable {n q h b : ℕ} {p : DynamicPlan q h b} {original Y blocks : Finset (Site n)} {ε : ℝ}
namespace Snapshot

namespace Account
variable {s : Snapshot p original Y blocks ε} {k M : ℕ} {W : Type*} (a : Account s k M W)

def Exhausted := ∀ f, M ≤ a.log.uses (h+1) f → f ∈ a.retired

/-- A candidate currently present in the repaired physical template has a
fresh bundle through every root face. -/
theorem room (rq : h+1≤q) (paid : a.Exhausted) {i : Generation n} (live : i∈a.gen.ids) :
    ∀ f∈i.roots (h+1), a.log.uses (h+1) f<M := by
  intro f hf
  exact lt_of_not_ge fun full =>
    s.ticket_allowed rq (a.gen.ticket_mem live) hf (a.removed (paid f full))

theorem install_exhausted (rq : h+1≤q) (paid : a.Exhausted) (ready : a.log.Ready a.gen.ids) {i : Generation n}
    (pending : i∈a.log.pending a.gen.ids) (result : Option W) (v : Site n)
    (valid : result=none → v∈i.roots (h+1)) (d : Batch s)
    (large : p.order≤n) (pos : 0<ε) (small : ε≤p.tolerance) (scale : 1≤ε*n)
    (lowerFresh : Disjoint a.lower d.drops) (upper : d.retired = a.log.retireNow (h+1) M i result v) :
    (a.install rq ready pending result v valid d large pos small scale lowerFresh upper).Exhausted := by
  intro f spent
  change f ∈ a.retired ∪ d.retired
  change M ≤ (a.log.record i result v).uses (h+1) f at spent
  by_cases root : f ∈ i.roots (h+1)
  · rw [upper]
    exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨root,spent⟩))
  · rw [a.log.uses_record (a.log.pending_fresh ready pending),ite_eq_right root] at spent
    exact mem_union_left _ (paid f spent)

end Account

/-- U is the closure/role state, W the switch witness, and Z the obstruction
certificate supplied only when a post-attempt closure cannot be completed. -/
structure Control (p : DynamicPlan q h b) (original Y blocks : Finset (Site n)) (ε : ℝ) (M : ℕ)
    (W U Z : Type*) where
  epoch : ℕ
  snap : Snapshot p original Y blocks ε
  book : Account snap epoch M (ℕ × W)
  visits : List W
  indexed : book.log.Indexed visits
  context : U
  refused : Option Z
  ready : refused = none → book.log.Ready book.gen.ids
  exhausted : refused = none → book.Exhausted

namespace Control
variable {M : ℕ} {W U Z X : Type*}
variable (st : Control p original Y blocks ε M W U Z)

def start (s : Snapshot p original Y blocks ε) (ctx : U) (rq : h+1≤q) (ep : 0≤ε) (mp : 0<M) :
    Control p original Y blocks ε M W U Z where
  epoch := 0
  snap := s
  book := Account.initial s rq ep
  visits := []
  indexed := Register.indexed_empty
  context := ctx
  refused := none
  ready _ := by simp [Account.initial,Register.Ready,Register.failed,Register.empty]
  exhausted _ f := by simp [Account.initial,Register.uses,Register.empty,mp.ne']

/-- Selection takes place before any current bundle is revealed. -/
structure Choice where
  id : Generation n
  running : st.refused = none
  pending : id ∈ st.book.log.pending st.book.gen.ids

def choose : Option st.Choice :=
  if ok : st.refused = none ∧ (st.book.log.pending st.book.gen.ids).Nonempty then
    some ⟨ok.2.choose,ok.1,ok.2.choose_spec⟩ else none

theorem choose_none : st.choose=none ↔ st.refused≠none ∨ st.book.log.pending st.book.gen.ids=∅ := by
  unfold choose
  split <;> rename_i test
  · simp [test.1,test.2.ne_empty]
  · simp only [true_iff]
    by_cases no : st.refused=none
    · exact Or.inr (Finset.not_nonempty_iff_eq_empty.mp fun live => test ⟨no,live⟩)
    · exact Or.inl no

namespace Choice
variable {st} (c : st.Choice)

theorem live : c.id∈st.book.gen.ids := (mem_sdiff.mp c.pending).1
theorem fresh : c.id∉st.book.log.attempts := st.book.log.pending_fresh (st.ready c.running) c.pending

theorem has_face (rq : h+1≤q) : (c.id.roots (h+1)).Nonempty := by
  have rank := (st.snap.state.current rq).1.uniform c.id.2 (st.book.gen.ticket_mem c.live)
  apply powersetCard_nonempty.mpr
  rw [rank]
  exact rq

def victim (rq : h+1≤q) : Site n := (c.has_face rq).choose

theorem victim_mem (rq : h+1≤q) : c.victim rq ∈ c.id.roots (h+1) := (c.has_face rq).choose_spec

end Choice

def roots := st.choose.elim ∅ fun i => i.id.roots (h+1)

def tagged (result : Option W) := result.map (fun w => (st.visits.length,w))

/-- A completed post-attempt closure must supply exactly the immediate
retirements and a batch of genuinely new lower deletions. -/
structure Closed (c : st.Choice) (rq : h+1≤q) (result : Option W) where
  batch : Batch st.snap
  fresh : Disjoint st.book.lower batch.drops
  retires : batch.retired = st.book.log.retireNow (h+1) M c.id (st.tagged result) (c.victim rq)

/-- The closure callback returns either its obstruction certificate or a real
repair batch. Inputs include only the pre-attempt state and current bundle
outcomes. U may contain all accumulated role requests and damage sets. -/
structure Policy (p : DynamicPlan q h b) (original Y blocks : Finset (Site n)) (ε : ℝ) (M : ℕ)
    (W U Z X : Type*) (rq : h+1≤q) where
  host : Finset (Site n × Site n)
  options : ∀ st : Control p original Y blocks ε M W U Z, st.Choice → Finset X
  code : ∀ st : Control p original Y blocks ε M W U Z, st.Choice → X → Finset (Site n × Site n)
  witness : ∀ st : Control p original Y blocks ε M W U Z, st.Choice → X → W
  post : ∀ (st : Control p original Y blocks ε M W U Z) (c : st.Choice),
    Finset (ArmLists.Bit (Site n) (Site n)) → (result : Option W) → U × (Z ⊕ st.Closed c rq result)

variable {rq : h+1≤q} (P : Policy p original Y blocks ε M W U Z X rq)
variable (large : p.order≤n) (pos : 0<ε) (small : ε≤p.tolerance) (scale : 1≤ε*n)

def applyResult (c : st.Choice) (out : Option W) (ctx : U) (post : Z ⊕ st.Closed c rq out) :
    Control p original Y blocks ε M W U Z :=
  let ready := st.ready c.running
  let valid := fun _ : st.tagged out=none => c.victim_mem rq
  match post with
  | .inl obstruction =>
    ⟨st.epoch,st.snap,st.book.note rq c.live c.fresh (st.tagged out) (c.victim rq),
      st.visits++out.toList,Register.indexed_record st.indexed c.fresh out _,ctx,some obstruction,
      (fun h => by cases h),(fun h => by cases h)⟩
  | .inr closed =>
    ⟨st.epoch+1,closed.batch.advance large pos small scale,
      st.book.install rq ready c.pending (st.tagged out) (c.victim rq) valid closed.batch
        large pos small scale closed.fresh closed.retires,
      st.visits++out.toList,Register.indexed_record st.indexed c.fresh out _,ctx,none,
      fun _ => st.book.install_ready rq ready c.pending _ _ valid _ large pos small scale closed.fresh closed.retires,
      fun _ => st.book.install_exhausted rq (st.exhausted c.running) ready c.pending _ _ valid _
        large pos small scale closed.fresh closed.retires⟩

theorem result_log (c : st.Choice) (out : Option W) (ctx : U) (post : Z ⊕ st.Closed c rq out) :
    (st.applyResult large pos small scale c out ctx post).book.log =
      st.book.log.record c.id (st.tagged out) (c.victim rq) := by cases post <;> rfl

theorem result_visits (c : st.Choice) (out : Option W) (ctx : U) (post : Z ⊕ st.Closed c rq out) :
    (st.applyResult large pos small scale c out ctx post).visits = st.visits++out.toList := by cases post <;> rfl

namespace Policy

def update (st : Control p original Y blocks ε M W U Z) (bits : Finset (ArmLists.Bit (Site n) (Site n)))
    (winner : Option (ℕ×X)) : Control p original Y blocks ε M W U Z :=
  match st.choose with
  | none => st
  | some c =>
    let out := winner.map (fun w => P.witness st c w.2)
    let data := P.post st c bits out
    st.applyResult large pos small scale c out data.1 data.2

/-- Concrete interface to the independent per-face bundle array. -/
def machine : ArmLists.Installation (Site n) (Site n) X (Control p original Y blocks ε M W U Z) where
  faces := ordinary n (h+1)
  host := P.host
  roots := Control.roots
  options st := st.choose.elim ∅ (P.options st)
  code st := st.choose.elim (fun _ => ∅) (P.code st)
  update := P.update large pos small scale

end Policy
end Control
end Snapshot
end DesignThresholds.Template.TopPlacement
