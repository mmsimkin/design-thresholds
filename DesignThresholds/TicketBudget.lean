module

public import DesignThresholds.TicketRun

@[expose] public section

/-! The probabilistic failure budget on actual ordinary ticket generations.
A final proposed deletion batch may be refused without losing its charge. -/
noncomputable section
open Classical Finset
namespace DesignThresholds.Template.TopPlacement.Snapshot
variable {n q h b M : ℕ} {p : DynamicPlan q h b} {original Y blocks : Finset (Site n)} {ε : ℝ}
variable {W U Z X : Type*} {rq : h+1≤q}

/-- A refusal can leave the last batch unpublished. Count its proposed
retirements immediately, still under the same per-face and failure budgets. -/
theorem Account.proposed_charge {st : Snapshot p original Y blocks ε} {k : ℕ} (a : Account st k M W)
    (rq : h+1≤q) (mp : 0<M) {i : Generation n} (live : i∈a.gen.ids) (fresh : i∉a.log.attempts)
    (result : Option W) (face : Site n) :
    let next := a.note rq live fresh result face
    ((a.retired ∪ a.log.retireNow (h+1) M i result face).card:ℝ) ≤ next.log.failed.card+
      next.log.attempts.card*(q.choose (h+1):ℝ)/M := by
  let next := a.note rq live fresh result face
  apply Cascade.retirement_charge next.log.attempts next.log.failed (Generation.roots (h+1)) next.log.victim
    (a.retired∪a.log.retireNow (h+1) M i result face) (Nat.cast_pos.mpr mp)
  · intro j hj
    rw [Generation.roots,card_powersetCard,next.rank j hj]
  · intro f hf
    have charged : f ∈ next.log.failedFaces ∨ M≤next.log.uses (h+1) f :=
      (mem_union.mp hf).elim (next.reasons f) (fun now => a.log.retire_reason result face now)
    exact charged.imp_right Nat.cast_le.mpr

namespace Control
local notation "State" => Control p original Y blocks ε M W U Z

/-- When every current generation is installed, every physical template
ticket has its own distinct successful position in the persistent role list. -/
theorem physical_positions (st : State) (done : st.book.gen.ids ⊆ st.book.log.installed st.book.gen.ids) :
    ∃ pos : ↥st.snap.state.tickets ↪ Fin st.visits.length, ∀ t : st.snap.state.tickets,
      ∃ i ∈ st.book.gen.ids, i.2=t.val ∧ st.book.log.outcome i=some ((pos t).val,st.visits[pos t]) := by
  let G := st.book.gen
  let F : ↥G.ids → ↥st.snap.state.tickets := fun i => ⟨i.val.2,G.ticket_mem i.property⟩
  have bij : Function.Bijective F := by
    constructor
    · intro i j eq
      exact Subtype.ext (G.unique i.property j.property (congrArg Subtype.val eq))
    · rintro ⟨t,ht⟩
      have h : t ∈ G.ids.image Prod.snd := G.physical.symm ▸ ht
      obtain ⟨i,hi,eq⟩ := mem_image.mp h
      exact ⟨⟨i,hi⟩,Subtype.ext eq⟩
  let e := Equiv.ofBijective F bij
  obtain ⟨pos,record⟩ := st.book.log.visit_embedding st.indexed G.ids G.ids done
  refine ⟨e.symm.toEmbedding.trans pos,?_⟩
  intro t
  exact ⟨(e.symm t).val,(e.symm t).property,congrArg Subtype.val (e.apply_symm_apply t),record _⟩

/-- All reported estimates are on the one fixed initial physical array, even
if a prepared role draw determines the runtime policy and its state type. -/
theorem unread_host {I B A S A' S' : Type*} [DecidableEq I] [DecidableEq B]
    (D : ArmLists.Installation I B A S) (D' : ArmLists.Installation I B A' S') (M L : ℕ)
    (same : D.host = D'.host) (u : I → ℕ) : D.unread M L u = D'.unread M L u := by
  simp only [ArmLists.Installation.unread,same]

namespace Policy
variable (P : Policy p original Y blocks ε M W U Z X rq)
variable (large : p.order≤n) (pos : 0<ε) (small : ε≤p.tolerance) (scale : 1≤ε*n)
local notation "D" => P.machine large pos small scale

def cutoff (n r M : ℕ) (c : ℝ) :=
  ((M*(ordinary n r).card:ℕ):ℝ)*Real.exp (-c*ArmLists.listCount n)+(n:ℝ)^((3/4:ℝ)*r)

def stage (snap : Snapshot p original Y blocks ε) (ctx : U) (mp : 0<M)
    (H : Finset (ArmLists.Bit (Site n) (Site n))) (j : ℕ) :=
  ((D).run M (ArmLists.listCount n) j (Control.start snap ctx rq pos.le mp,fun _ => 0) H).1

/-- The stopped prefix event is stated in terms of the persisted failure
register, with a physical source that can be fixed before P is chosen. -/
theorem failed_prefix {A S : Type*} (fixed : ArmLists.Installation (Site n) (Site n) A S)
    (same : P.host = fixed.host) {pa c : ℝ} {good : State → (Site n → ℕ) → Prop}
    (hp : 0≤pa) (hp' : pa≤1) (cp : 0≤c) (hn : 0<n) (mp : 0<M)
    (snap : Snapshot p original Y blocks ε) (ctx : U)
    (data : (D).Supply M (ArmLists.listCount n) pa c good)
    (startOK : good (Control.start snap ctx rq pos.le mp) (fun _ => 0)) :
    Bernoulli.prob (fixed.unread M (ArmLists.listCount n) (fun _ => 0)) pa (fun H =>
      ∃ j ≤ M*(ordinary n (h+1)).card, cutoff n (h+1) M c ≤
        (P.stage large pos small scale snap ctx mp H j).book.log.failed.card) ≤
      Real.exp (-(n:ℝ)^(((h+1:ℕ):ℝ)/2)/(4*M)) := by
  let start := Control.start (W:=W) (Z:=Z) snap ctx rq pos.le mp
  have init (f) : 0 = start.book.log.uses (h+1) f := by
    simp [start,Control.start,Account.initial,Register.empty,Register.uses]
  have cap : ((M*(D).faces.card:ℕ):ℝ)≤(M:ℝ)*(n:ℝ)^(h+1) := by
    change ((M*(ordinary n (h+1)).card:ℕ):ℝ) ≤ _
    rw [card_ordinary]
    exact_mod_cast Nat.mul_le_mul_left M (Nat.choose_le_pow n (h+1))
  have tail := (D).prefix_bound (r:=h+1) hn (show (1:ℝ)≤M by exact_mod_cast mp) hp hp' cp data startOK cap
  rw [← unread_host (D) fixed M _ same]
  apply le_trans _ tail
  apply Bernoulli.prob_mono_event hp hp'
  rintro H _ ⟨j,hj,bad⟩
  have cnt := (P.run_counts large pos small scale (ArmLists.listCount n) j start _ H init).2
  have zero : start.book.log.failed.card=0 := by
    simp [start,Control.start,Account.initial,Register.failed,Register.empty]
  rw [zero,zero_add] at cnt
  refine ⟨j,hj,?_⟩
  change cutoff n (h+1) M c ≤ _
  rw [← cnt]
  exact bad

/-- On the complementary event every prefix, including a refused one,
satisfies the template-size and retirement bounds with the same F_n. -/
theorem all_prefixes (snap : Snapshot p original Y blocks ε) (ctx : U) (mp : 0<M)
    (H : Finset (ArmLists.Bit (Site n) (Site n))) (c : ℝ)
    (limit : 2*p.retirementPrice*(q.choose (h+1))≤M)
    (safe : ¬ ∃ j ≤ M*(ordinary n (h+1)).card, cutoff n (h+1) M c ≤
      (P.stage large pos small scale snap ctx mp H j).book.log.failed.card) :
    ∀ j≤M*(ordinary n (h+1)).card,
      let a := (P.stage large pos small scale snap ctx mp H j).book
      (a.log.attempts.card:ℝ) ≤ 2*(((h+2:ℕ):ℝ)*(p.lowerPrice*ε*(n:ℝ)^(h+1))+
        p.retirementPrice*cutoff n (h+1) M c) ∧
      (a.retired.card:ℝ) ≤ cutoff n (h+1) M c + a.log.attempts.card*(q.choose (h+1):ℝ)/M := by
  intro j hj
  let a := (P.stage large pos small scale snap ctx mp H j).book
  have paid : (a.log.failed.card:ℝ) ≤ cutoff n (h+1) M c :=
    (lt_of_not_ge (fun bad => safe ⟨j,hj,bad⟩)).le
  have result := a.attempt_budget pos.le mp limit
  have price : 0≤p.retirementPrice := by dsimp [DynamicPlan.retirementPrice]; positivity
  exact ⟨result.2.trans (by gcongr),result.1.trans (by gcongr)⟩

end Policy
end Control
end DesignThresholds.Template.TopPlacement.Snapshot
