module

public import DesignThresholds.TicketBudget

@[expose] public section

/-! Witness provenance in a full physical bundle array. All previously
successful witness records survive cancellations, with their original arms. -/
noncomputable section
open Classical Finset
namespace DesignThresholds.Template.TopPlacement.Snapshot.Control.Policy
variable {n q h b M : ℕ} {p : DynamicPlan q h b} {original Y blocks : Finset (Site n)} {ε : ℝ}
variable {W U Z X : Type*} {rq : h+1≤q}
local notation "State" => Control p original Y blocks ε M W U Z
variable (P : Policy p original Y blocks ε M W U Z X rq)
variable (large : p.order≤n) (pos : 0<ε) (small : ε≤p.tolerance) (scale : 1≤ε*n)
local notation "D" => (P.machine large pos small scale)

/-- Persistent property of the actual values stored at attempted generation IDs. -/
def Recorded (st : State) (property : Generation n → W → Prop) :=
  ∀ i∈st.book.log.attempts, ∀ j w, st.book.log.outcome i=some (j,w) → property i w

/-- Every newly stored success comes from an available assignment in the
first successful list, with all its physically stamped bits in the original
sample. This holds also for the final attempt of a refused closure. -/
theorem recorded_run (L j : ℕ) (st : State) (u : Site n → ℕ)
    (H full : Finset (ArmLists.Bit (Site n) (Site n))) (inFull : H⊆full)
    (property : Generation n → W → Prop) (initial : Recorded st property)
    (realizes : ∀ (st : State) (c : st.Choice) (x : X), x ∈ P.options st c →
      ∀ (u : Site n → ℕ) (l : ℕ), l<L →
      (P.code st c x).map (ArmLists.stamp u l)⊆full → property c.id (P.witness st c x)) :
    Recorded (((D).run M L j (st,u) H).1) property := by
  induction j generalizing st u H with
  | zero => exact initial
  | succ j ih =>
    let A := (D).exposure M L
    let F := H∩A.pool (st,u)
    let next := A.advance (st,u) F
    change Recorded (((D).run M L j next (H \ A.pool (st,u))).1) property
    apply ih _ _ _ ((sdiff_subset).trans inFull)
    change Recorded next.1 property
    by_cases live : (D).enabled M st u
    · have chosen : st.choose.isSome := by
        cases eq : st.choose with
        | none => simpa [machine,Control.roots,eq] using live.1
        | some _ => rfl
      obtain ⟨c,choice⟩ := Option.isSome_iff_exists.mp chosen
      let won := ArmLists.winner u ((D).options st) ((D).code st) L F
      have step : next.1 = P.update large pos small scale st F won := by
        dsimp only [next,A,ArmLists.Installation.exposure]; rw [ite_eq_left live]; rfl
      rw [step]
      intro i hi z w mem
      have update := P.update_log large pos small scale choice F won
      rw [update] at hi mem
      rcases mem_insert.mp hi with eq | old
      · subst i
        change Function.update _ c.id _ c.id = _ at mem
        rw [Function.update_self] at mem
        cases ew : won with
        | none => simp [ew,tagged] at mem
        | some pair =>
          rcases pair with ⟨l,x⟩
          have trace := ArmLists.winner_some ew
          have obs : x ∈ P.options st c := by simpa [machine,choice] using trace.2.1
          have bits : (P.code st c x).map (ArmLists.stamp u l) ⊆ F := by
            simpa [machine,choice] using trace.2.2.1
          have got := realizes st c x obs u l trace.1 (bits.trans (inter_subset_left.trans inFull))
          simp [tagged,ew] at mem
          exact mem.2 ▸ got
      · have ne : i ≠ c.id := fun eq => c.fresh (eq ▸ old)
        rw [Register.old_witness _ _ _ ne] at mem
        exact initial i old z w mem
    · have eq : next=(st,u) := by dsimp only [next,A,ArmLists.Installation.exposure]; rw [ite_eq_right live]
      rw [eq]
      exact initial

/-- Either the closure recorded its obstruction, or there is a simultaneous
injective activation position for every current physical ticket with all
the local properties of the installed switch. -/
theorem terminal_witnesses (L : ℕ) (snap : Snapshot p original Y blocks ε) (ctx : U) (mp : 0<M)
    (H : Finset (ArmLists.Bit (Site n) (Site n))) (property : Ticket n → W → Prop)
    (realizes : ∀ (st : State) (c : st.Choice) (x : X), x ∈ P.options st c →
      ∀ (u : Site n → ℕ) (l : ℕ), l<L →
      (P.code st c x).map (ArmLists.stamp u l)⊆H → property c.id.2 (P.witness st c x)) :
    let start := Control.start (W:=W) (Z:=Z) snap ctx rq pos.le mp
    let final := ((D).run M L (M*(ordinary n (h+1)).card) (start,fun _ => 0) H).1
    final.refused ≠ none ∨ ∃ idx : ↥final.snap.state.tickets ↪ Fin final.visits.length,
      ∀ t : final.snap.state.tickets, property t.val (final.visits[idx t]) := by
  let start := Control.start (W:=W) (Z:=Z) snap ctx rq pos.le mp
  let final := ((D).run M L (M*(ordinary n (h+1)).card) (start,fun _ => 0) H).1
  have log := P.recorded_run large pos small scale L (M*(ordinary n (h+1)).card) start (fun _ => 0) H H Subset.rfl
    (fun i w => property i.2 w) (by simp [Recorded,start,Control.start,Account.initial,Register.empty]) realizes
  rcases P.termination large pos small scale L snap ctx mp H with obstruction|done
  · exact Or.inl obstruction
  · obtain ⟨idx,record⟩ := final.physical_positions done
    refine Or.inr ⟨idx,?_⟩
    intro t
    obtain ⟨i,hi,eq,out⟩ := record t
    have attempted := (mem_filter.mp (done hi)).2.1
    exact eq ▸ log i attempted _ _ out

end DesignThresholds.Template.TopPlacement.Snapshot.Control.Policy
