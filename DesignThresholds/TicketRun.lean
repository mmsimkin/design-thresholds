module

public import DesignThresholds.TicketControl
public import DesignThresholds.OrdinaryInstallation

@[expose] public section

/-! Termination and the stochastic prefix estimates for the actual ordinary
saved-ticket installation machine. The arm source is unchanged by a
role-dependent choice of template, policy, and prepared role residuals. -/
noncomputable section
open Classical Finset
namespace DesignThresholds.Template.TopPlacement.Snapshot.Control

variable {n q h b M : ℕ} {p : DynamicPlan q h b} {original Y blocks : Finset (Site n)} {ε : ℝ}
variable {W U Z X : Type*} {rq : h+1≤q}
local notation "State" => Control p original Y blocks ε M W U Z

/-- Use a genuine ordering of this physical ticket's q distinct vertices. -/
def Choice.order {st : State} (c : st.Choice) (rq : h+1≤q) : Fin q ↪ Fin n :=
  let card := (st.snap.state.current rq).1.uniform c.id.2 (st.book.gen.ticket_mem c.live)
  let eq := Fintype.equivFinOfCardEq (α := ↥c.id.2.2.2) ((Fintype.card_coe _).trans card)
  eq.symm.toEmbedding.trans (Function.Embedding.subtype _)

theorem Choice.order_root {st : State} (c : st.Choice) (rq : h+1≤q) :
    univ.map (c.order rq) = c.id.2.2.2 := by
  let card := (st.snap.state.current rq).1.uniform c.id.2 (st.book.gen.ticket_mem c.live)
  let eq := Fintype.equivFinOfCardEq (α := ↥c.id.2.2.2) ((Fintype.card_coe _).trans card)
  ext v
  constructor
  · intro hv
    obtain ⟨j,_,rfl⟩ := mem_map.mp hv
    exact (eq.symm j).property
  · intro hv
    exact mem_map.mpr ⟨eq ⟨v,hv⟩,mem_univ _,congrArg Subtype.val (eq.symm_apply_apply ⟨v,hv⟩)⟩

namespace Policy
variable (P : Policy p original Y blocks ε M W U Z X rq)
variable (large : p.order≤n) (pos : 0<ε) (small : ε≤p.tolerance) (scale : 1≤ε*n)
local notation "D" => P.machine large pos small scale

theorem enabled_iff {st : State} {u : Site n → ℕ}
    (consistent : ∀ f, u f=st.book.log.uses (h+1) f) :
    (D).enabled M st u ↔ st.choose.isSome := by
  cases eq : st.choose with
  | none => simp [ArmLists.Installation.enabled,machine,Control.roots,eq]
  | some c =>
    simp only [Option.isSome_some,iff_true]
    change (Control.roots st).Nonempty ∧ Control.roots st ⊆ ordinary n (h+1) ∧ _
    simp only [Control.roots,eq,Option.elim_some]
    exact ⟨c.has_face rq,fun _ hf => mem_ordinary.mpr (mem_powersetCard.mp hf).2,
      fun f hf => (consistent f) ▸ st.book.room rq (st.exhausted c.running) c.live f (by simpa [machine,roots,eq] using hf)⟩

theorem update_log {st : State} {c : st.Choice} (choice : st.choose=some c)
    (H : Finset (ArmLists.Bit (Site n) (Site n))) (win : Option (ℕ×X)) :
    (P.update large pos small scale st H win).book.log =
      st.book.log.record c.id (st.tagged (win.map (fun w => P.witness st c w.2))) (c.victim rq) := by
  unfold update
  rw [choice]
  apply result_log

/-- Actual failed-generation counts and per-face counters coincide with the
stochastic failure count and bundle cursors throughout the same run. -/
theorem run_counts (L j : ℕ) (st : State) (u : Site n → ℕ) (H : Finset (ArmLists.Bit (Site n) (Site n)))
    (consistent : ∀ f, u f=st.book.log.uses (h+1) f) :
    let next := (D).run M L j (st,u) H
    (∀ f,next.2 f=next.1.book.log.uses (h+1) f) ∧
      next.1.book.log.failed.card = st.book.log.failed.card+((D).exposure M L).count j (st,u) H := by
  induction j generalizing st u H with
  | zero => exact ⟨consistent,(Nat.add_zero _).symm⟩
  | succ j ih =>
    let A := (D).exposure M L
    let F := H∩A.pool (st,u)
    let next := A.advance (st,u) F
    have step : (∀ f, next.2 f = next.1.book.log.uses (h+1) f) ∧
        next.1.book.log.failed.card = st.book.log.failed.card + (if A.fails (st,u) F then 1 else 0) := by
      cases choice : st.choose with
      | none =>
        have out : ¬ (D).enabled M st u := fun e => by simpa [choice] using (P.enabled_iff large pos small scale consistent).mp e
        have nextEq : next = (st,u) := by
          dsimp only [next,A,ArmLists.Installation.exposure]; rw [ite_eq_right out]
        rw [nextEq]
        have nf : ¬A.fails (st,u) F := fun h => out h.1
        simp [nf,consistent]
      | some c =>
        have live := (P.enabled_iff large pos small scale consistent).mpr (by simp [choice])
        let w := ArmLists.winner u ((D).options st) ((D).code st) L F
        have reg := P.update_log large pos small scale choice F w
        have newState : next=(P.update large pos small scale st F w,(D).spend st u) := by
          dsimp only [next,A,ArmLists.Installation.exposure]; rw [ite_eq_left live]; rfl
        rw [newState]
        simp only [reg]
        constructor
        · intro f
          rw [st.book.log.uses_record c.fresh,ArmLists.Installation.spend,consistent]
          simp [machine,Control.roots,choice]
        · rw [st.book.log.failure_count c.fresh]
          have yes : A.fails (st,u) F ↔ w=none := ⟨And.right,And.intro live⟩
          cases e : w with
          | none => simp [tagged,yes.mpr e]
          | some x => simp [tagged,show ¬A.fails (st,u) F from fun h => by simpa [e] using yes.mp h]
    have tail := ih next.1 next.2 (H \ A.pool (st,u)) step.1
    change (∀ f, ((D).run M L j next (H \ A.pool (st,u))).2 f = _) ∧ _
    refine ⟨tail.1,?_⟩
    change ((D).run M L j next (H \ A.pool (st,u))).1.book.log.failed.card =
      st.book.log.failed.card + ((if A.fails (st,u) F then 1 else 0) + A.count j next (H \ A.pool (st,u)))
    rw [← Nat.add_assoc,← step.2]
    exact tail.2

/-- At the full deterministic horizon there is either a named closure
obstruction or every current generation has a surviving installed witness. -/
theorem termination (L : ℕ) (snap : Snapshot p original Y blocks ε) (ctx : U) (mp : 0<M)
    (H : Finset (ArmLists.Bit (Site n) (Site n))) :
    let start := Control.start (W:=W) (Z:=Z) snap ctx rq pos.le mp
    let final := ((D).run M L (M*(ordinary n (h+1)).card) (start,fun _ => 0) H).1
    final.refused≠none ∨ final.book.gen.ids ⊆ final.book.log.installed final.book.gen.ids := by
  let start := Control.start (W:=W) (Z:=Z) snap ctx rq pos.le mp
  let final := (D).run M L (M*(ordinary n (h+1)).card) (start,fun _ => 0) H
  have stop : ¬(D).enabled M final.1 final.2 := (D).initial_stopped M L start H
  have matchCursor := (P.run_counts large pos small scale L (M*(ordinary n (h+1)).card) start (fun _ => 0) H (by
    simp [start,Control.start,Account.initial,Register.uses,Register.empty])).1
  have none : final.1.choose=none := by
    cases h : final.1.choose with
    | none => rfl
    | some c => exact False.elim (stop ((P.enabled_iff large pos small scale (st:=final.1) (u:=final.2) matchCursor).mpr (by simp [h])))
  exact (final.1.choose_none.mp none).imp_right (fun no => sdiff_eq_empty_iff_subset.mp no)

end Policy
end DesignThresholds.Template.TopPlacement.Snapshot.Control
