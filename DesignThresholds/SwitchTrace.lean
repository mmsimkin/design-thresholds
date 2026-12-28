module

public import DesignThresholds.SwitchMachine
public import DesignThresholds.TicketWitnesses

@[expose] public section

/-! Provenance of every actual successful visit and its sampled arms, including
the last visit when a closure refuses a batch. -/
noncomputable section
namespace DesignThresholds.Switch.Machine
open Finset Shared Template.TopPlacement
open scoped Classical
variable {q h n b M : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Zero A]
variable (e : Data q h n A)
variable {p : DynamicPlan q h b} {original Y blocks : Finset (Site n)} {ε : ℝ} {G Z : Type*}
variable (close : Closure e p original Y blocks ε M G Z)
variable (large : p.order≤n) (pos : 0<ε) (small : ε≤p.tolerance) (scale : 1≤ε*n)
local notation "State" => e.State p original Y blocks ε M G Z
local notation "D" => (Snapshot.Control.Policy.machine (policy e close) large pos small scale)

theorem post_bounds (s : e.History) (out : Option (Visit q A n)) :
    let t := postHistory e s out
    t.visits.length ≤ s.visits.length+1 ∧ s.used⊆t.used ∧ s.lost⊆t.lost := by
  cases out with
  | none => exact ⟨Nat.le_succ _,Subset.rfl,Subset.rfl⟩
  | some v =>
    by_cases hv : v.f∈options e s v.g
    · have z := post_some e s v hv
      exact ⟨by simp only [z.1,List.length_append,List.length_singleton]; exact le_rfl,z.2.2⟩
    · simp [postHistory,hv]

structure Trace (st : State) : Prop where
  aligned : st.context.1.visits=st.visits
  length : st.visits.length ≤ st.book.log.attempts.card
  mask : ∀ v∈st.visits,v.faces (h+1)⊆Mask.vertices e.full e.color

theorem trace_start (snap : Snapshot p original Y blocks ε) (g : G) (hp : 0≤ε) (mp : 0<M) :
    Trace e (Snapshot.Control.start (W:=Visit q A n) (Z:=Z) snap (RoleHistory.start e.prepared,g) e.rq hp mp) :=
  ⟨rfl,by simp [Snapshot.Control.start,Snapshot.Account.initial,Register.empty],by simp [Snapshot.Control.start]⟩

private theorem result_ctx (st : State) (c : st.Choice) (out : Option (Visit q A n)) (ctx : e.History × G)
    (cl : Z ⊕ st.Closed c e.rq out) : (st.applyResult large pos small scale c out ctx cl).context=ctx := by
  cases cl <;> rfl

theorem trace_step (st : State) (u : Site n→ℕ) (L : ℕ) (F : e.Bits) (old : Trace e st) :
    Trace e ((D).update st F (ArmLists.winner u ((D).options st) ((D).code st) L F)) := by
  cases chosen : st.choose with
  | none => simpa [Snapshot.Control.Policy.machine,Snapshot.Control.Policy.update,chosen] using old
  | some c =>
    let P := policy e close
    let win := ArmLists.winner u (P.options st c) (P.code st c) L F
    let out := win.map (fun w => P.witness st c w.2)
    let after := postHistory e st.context.1 out
    let post := close st c out after
    let next := st.applyResult large pos small scale c out (after,post.1) post.2
    have eq : (D).update st F (ArmLists.winner u ((D).options st) ((D).code st) L F)=next := by
      simp [Snapshot.Control.Policy.machine,Snapshot.Control.Policy.update,chosen,next,post,after,out,win,P,policy]
    rw [eq]
    have vs : next.visits=st.visits++out.toList := st.result_visits .. 
    have ctx : next.context=(after,post.1) := result_ctx e large pos small scale .. 
    have log : next.book.log=st.book.log.record c.id (st.tagged out) (c.victim e.rq) := st.result_log ..
    refine ⟨?_,?_,?_⟩
    · rw [ctx,vs]; exact (post_visits e close st c u L F).trans (congrArg (·++out.toList) old.aligned)
    · rw [vs,log,List.length_append]
      change _ ≤ (insert c.id st.book.log.attempts).card
      rw [card_insert_of_notMem c.fresh]
      exact Nat.add_le_add old.length (by cases out <;> simp)
    · rw [vs]
      intro v hv
      rcases List.mem_append.mp hv with prev|added
      · exact old.mask v prev
      · cases hit : win with
        | none => simp [out,hit] at added
        | some w =>
          have valid := ArmLists.winner_some hit
          have cert := winner_certificate e close st c w.2 valid.2.1 u w.1 F valid.2.2.1
          have ident : v=P.witness st c w.2 := by simpa [out,hit] using added
          exact ident ▸ cert.2.1

theorem trace_run (L j : ℕ) (st : State) (u : Site n→ℕ) (H : e.Bits) (old : Trace e st) :
    Trace e (((D).run M L j (st,u) H).1) := by
  induction j generalizing st u H with
  | zero => exact old
  | succ j ih =>
    let E := (D).exposure M L
    let F := H∩E.pool (st,u)
    let next := E.advance (st,u) F
    change Trace e (((D).run M L j next (H \ E.pool (st,u))).1)
    apply ih _ _ _ 
    by_cases live : (D).enabled M st u
    · change Trace e ((E.advance (st,u) F).1)
      simpa only [E,ArmLists.Installation.exposure,ite_eq_left live] using trace_step e close large pos small scale st u L F old
    · have unchanged : next=(st,u) := by dsimp only [next,E,ArmLists.Installation.exposure]; rw [ite_eq_right live]
      exact (congrArg Prod.fst unchanged).symm ▸ old

theorem Trace.used {st : State} (old : Trace e st) :
    st.context.1.used⊆Mask.vertices e.full e.color := by
  apply st.context.1.used_subset
  · intro b hb f hf
    obtain ⟨_,_,all,a,ok⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨all hf,_,ok ⟨f,hf⟩⟩
  · rw [old.aligned]; exact old.mask

private theorem transport_positions {T W : Type*} (K L : List W) (eq : K=L) (pos : T ↪ Fin L.length)
    (goal : T → W → Prop) (ok : ∀t,goal t (L.get (pos t))) : ∃ f : T ↪ Fin K.length,∀t,goal t (K.get (f t)) := by
  subst L; exact ⟨pos,ok⟩

/-- At termination successful current tickets have matching role-history
positions and arms from the actual arm sample. A refused batch carries its
obstruction instead. The proof imposes no independence after the draws. -/
theorem terminal (L : ℕ) (snap : Snapshot p original Y blocks ε) (g : G) (mp : 0<M) (F : e.Bits) :
    let initial := Snapshot.Control.start (W:=Visit q A n) (Z:=Z) snap (RoleHistory.start e.prepared,g) e.rq pos.le mp
    let final := ((D).run M L (M*(ordinary n (h+1)).card) (initial,fun _=>0) F).1
    Trace e final ∧ (final.refused≠none ∨
      ∃ ix : ↥final.snap.state.tickets ↪ Fin final.context.1.visits.length, ∀ t,
        let v := final.context.1.visits.get (ix t)
        univ.map v.g=t.val.2.2 ∧ ∀ a : Arm q (h+1),v.row e.sw (.inr a)∈F.image (fun z=>z.2.1.2) \ e.forbidden) := by
  intro initial final
  have trace : Trace e final := trace_run e close large pos small scale L _ initial _ F (trace_start e snap g pos.le mp)
  let property (t : Ticket n) (v : Visit q A n) := univ.map v.g=t.2.2 ∧
    ∀ a : Arm q (h+1),v.row e.sw (.inr a)∈F.image (fun z=>z.2.1.2) \ e.forbidden
  have terminal := (policy e close).terminal_witnesses large pos small scale L snap (RoleHistory.start e.prepared,g) mp F
    property (fun st c f hf u l _ hl => by
      have proof := winner_certificate e close st c f hf u l F hl
      exact ⟨proof.1,proof.2.2⟩)
  refine ⟨trace,terminal.imp_right ?_⟩
  rintro ⟨ix,ok⟩
  exact transport_positions _ _ trace.aligned ix (fun t => property t.val) ok

end DesignThresholds.Switch.Machine
