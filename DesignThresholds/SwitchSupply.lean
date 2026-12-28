module

public import DesignThresholds.SwitchMachine

@[expose] public section

/-! Conditional geometric supply for the actual arm machine on every enabled ticket. -/
noncomputable section
namespace DesignThresholds.Switch.Machine
open Finset Shared Template.TopPlacement
open scoped Classical
variable {q h n b M : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Zero A]

/-- The overload cutoff is chosen using only the mask's placement density
and the finite switch, before lower-rank tolerances or the order of the host. -/
def overloadTolerance (sw : Switch.Pattern q (h+1) A) {α : ℝ} (hp : 0<α) : ℝ :=
  (RoleHistory.usable sw (Nat.succ_pos h) hp).choose

theorem overloadTolerance_pos (sw : Switch.Pattern q (h+1) A) {α : ℝ} (hp : 0<α) :
    0<overloadTolerance sw hp := (RoleHistory.usable sw (Nat.succ_pos h) hp).choose_spec.1

variable (e : Data q h n A)
variable {p : DynamicPlan q h b} {original Y blocks : Finset (Site n)} {ε : ℝ} {G Z : Type*}
variable (close : Closure e p original Y blocks ε M G Z)
variable (large : p.order≤n) (pos : 0<ε) (small : ε≤p.tolerance) (scale : 1≤ε*n)
local notation "State" => e.State p original Y blocks ε M G Z
local notation "D" => (Snapshot.Control.Policy.machine (policy e close) large pos small scale)

/-- On good closed states, eligibility and nonoverload are tested on the
selected ticket. All other hypotheses of the arm-list probability bound,
including disjointness of slots, follow from the physical switch itself. -/
theorem supply {α : ℝ} (hp : 0<α) (maskCount : ∀ g : Fin q ↪ Fin n,(univ.map g).powersetCard (h+1)⊆e.full →
      α*(n:ℝ)^Fintype.card (Fresh q A)≤(Mask.available e.sw g e.full e.forbidden e.color).card)
    (L : ℕ) (sized : 2≤(n:ℝ)^(q-(h+1))) (np : 0<n) (good : State→(Site n→ℕ)→Prop)
    (safe : ∀ st u,good st u → ∀ c : st.Choice,
      c.id.roots (h+1)⊆e.full ∧ ∀ S⊆c.id.2.2.2,S.card<h+1 →
        (degree st.context.1.used S:ℝ)≤overloadTolerance e.sw hp*(n:ℝ)^((h+1)-S.card) ∧
        (degree st.context.1.lost S:ℝ)≤overloadTolerance e.sw hp*(n:ℝ)^(q-S.card))
    (closed : ∀ st u,good st u → (D).enabled M st u → ∀ F⊆ArmLists.batch u ((D).localPool st) L,
      good ((D).update st F (ArmLists.winner u ((D).options st) ((D).code st) L F)) ((D).spend st u)) :
    (D).Supply M L (((n:ℝ)^(q-(h+1)))⁻¹)
      ((α/2)*Real.exp (-2*(q.choose (h+1):ℝ))/(1+(q.choose (h+1):ℝ)*q)^((q.choose (h+1))*(q-(h+1)))) good := by
  let slotFn (st : State) := st.choose.elim (fun _ => ∅) (fun c => armSlots e.sw (c.order e.rq))
  apply ArmLists.Installation.supply_of_placements D good (fun _ => id) slotFn (fun _ _ => univ) sized np _ closed
  intro st u hg live
  obtain ⟨c,chosen⟩ : ∃ c,st.choose=some c := by
    cases eq : st.choose with
    | none => simpa [Snapshot.Control.Policy.machine,Snapshot.Control.roots,eq] using live.1
    | some c => exact ⟨c,rfl⟩
  let g := c.order e.rq
  have roots : (D).roots st=(univ.map g).powersetCard (h+1) := by
    change st.choose.elim ∅ _=_
    rw [chosen]; change c.id.2.2.2.powersetCard (h+1)=_
    rw [show univ.map g=c.id.2.2.2 from c.order_root e.rq]
  have opts : (D).options st=options e st.context.1 g := by simp [Snapshot.Control.Policy.machine,chosen,policy,g]
  have code : (D).code st=armCode e.sw g := by simp [Snapshot.Control.Policy.machine,chosen,policy,g]
  have slots : slotFn st=armSlots e.sw g := by simp [slotFn,chosen,g]
  have localPool : (D).localPool st=(armHost q (h+1) n).filter (fun t=>t.1∈(univ.map g).powersetCard (h+1)) := by
    unfold ArmLists.Installation.localPool; rw [roots]; rfl
  have inj (f) (hf:f∈options e st.context.1 g) := ((mem_uncoloured ..).mp (options_cert e hf).1).1
  have safeRoot := safe st u hg c
  have ordered : univ.map g=c.id.2.2.2 := c.order_root e.rq
  have raw := maskCount g (by rw [ordered]; exact safeRoot.1)
  have remains := (RoleHistory.usable e.sw (Nat.succ_pos h) hp).choose_spec.2 n e.full e.forbidden e.color
    e.sample e.N e.D e.ν e.C e.prepared st.context.1 g (Mask.available e.sw g e.full e.forbidden e.color)
    (fun _ hf => mem_filter.mp hf) raw (fun S hs => safeRoot.2 S (ordered ▸ hs))
  rw [roots,localPool,opts,code,slots]
  refine ⟨by simp,arm_pool g e.rq,fun f hf => code_in_pool e.sw g f (inj f hf),fun _=>rfl,
    fun _=>by simp,?_,arm_disjoint e.sw g,fun _ hf=>slots_width e.sw g hf,
    fun f hf _ hF => (arm_block_size e.sw g f (inj f hf) hF).le,remains⟩
  exact fun _ _ => Fintype.mem_piFinset.mpr (fun _ => mem_univ _)

end DesignThresholds.Switch.Machine
