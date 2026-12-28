module

public import DesignThresholds.PhysicalArms
public import DesignThresholds.PhysicalSwitchAbsorber
public import DesignThresholds.SwitchOverload
public import DesignThresholds.MaskAvailability
public import DesignThresholds.TicketRun

@[expose] public section

/-! The actual ordered-switch choices, coded physical arms and role service
updates for the ordinary ticket-control machine. -/
noncomputable section
namespace DesignThresholds.Switch.Machine
open Finset Shared Template.TopPlacement
open scoped Classical
variable {q h n b M : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Zero A]

/-- Fixed before arm exposures: one mask, one prepared tagged role draw,
and the original physical prohibitions. -/
structure Data (q h n : ℕ) (A : Type*) [Fintype A] [DecidableEq A] [Zero A] where
  sw : Pattern q (h+1) A
  full : Finset (Site n)
  forbidden : Finset (Site n)
  color : Site n→Mask.Outcome (Mask.Palette q (h+1))
  sample : Finset (Role sw × Site n)
  N : ℕ
  D : ℝ
  ν : ℝ
  C : ℝ
  prepared : RoleDraw sw (Mask.ordinaryHost q (h+1) full forbidden color) sample N D ν C
  rq : h+1≤q
  space : q*Fintype.card A≤n

variable (e : Data q h n A)
abbrev Data.History := RoleHistory e.prepared
abbrev Data.State (p : DynamicPlan q h b) (original Y blocks : Finset (Site n)) (ε : ℝ) (M : ℕ) (G Z : Type*) :=
  Snapshot.Control p original Y blocks ε M (Visit q A n) (e.History × G) Z
abbrev Data.Bits (_e : Data q h n A) := Finset (ArmLists.Bit (Site n) (Site n))

variable {p : DynamicPlan q h b} {original Y blocks : Finset (Site n)} {ε : ℝ} {G Z : Type*}
local notation "State" => e.State p original Y blocks ε M G Z

def options (s : e.History) (g : Fin q ↪ Fin n) :=
  available e.sw g (Mask.available e.sw g e.full e.forbidden e.color) s.used (fun i => Pruning.support (s.current i))

theorem options_cert {s : e.History} {g : Fin q ↪ Fin n} {f : Fresh q A→Fin n} (hf : f∈options e s g) :
    f∈uncoloured e.sw g e.full e.forbidden ∧ Mask.coloredPlacement g f e.color :=
  mem_filter.mp (mem_filter.mp hf).1

def witness (g : Fin q ↪ Fin n) (f : Fresh q A→Fin n) : Visit q A n :=
  if hi : Function.Injective (place g f) then ⟨g,f,hi⟩ else fallbackVisit e.space

theorem witness_ok {s : e.History} {g : Fin q ↪ Fin n} {f : Fresh q A→Fin n} (hf : f∈options e s g) :
    (witness e g f).g=g ∧ (witness e g f).f=f := by
  have inj := ((mem_uncoloured ..).mp (options_cert e hf).1).1
  simp [witness,inj]

/-- On a certified success pin both states' service requests. An empty
outcome leaves all service states in place. -/
def postHistory (s : e.History) (out : Option (Visit q A n)) : e.History :=
  match out with
  | none => s
  | some v => if h : v.f∈options e s v.g then (s.install v _ h).choose else s

theorem post_some (s : e.History) (v : Visit q A n) (ok : v.f∈options e s v.g) :
    let t := postHistory e s (some v)
    t.visits=s.visits++[v] ∧ (∀ i,t.current i⊆s.current i) ∧ s.used⊆t.used ∧ s.lost⊆t.lost := by
  simpa only [postHistory,dite_eq_left ok] using (s.install v _ ok).choose_spec

/-- The closure can inspect the outcome and the post-installation role records. -/
abbrev Closure (e : Data q h n A) (p : DynamicPlan q h b) (original Y blocks : Finset (Site n))
    (ε : ℝ) (M : ℕ) (G Z : Type*) :=
  ∀ (st : e.State p original Y blocks ε M G Z) (c : st.Choice) (out : Option (Visit q A n))
    (_after : e.History), G × (Z ⊕ st.Closed c e.rq out)

variable (close : Closure e p original Y blocks ε M G Z)

def policy : Snapshot.Control.Policy p original Y blocks ε M (Visit q A n) (e.History × G) Z
    (Fresh q A→Fin n) e.rq where
  host := armHost q (h+1) n
  options st c := options e st.context.1 (c.order e.rq)
  code _ c := armCode e.sw (c.order e.rq)
  witness _ c := witness e (c.order e.rq)
  post st c _ out :=
    let after := postHistory e st.context.1 out
    let data := close st c out after
    ((after,data.1),data.2)

/-- All realized extra faces of a winner lie in the common mask. Its arms
are in the actually observed physical bits and avoid the original prohibition. -/
theorem winner_certificate (st : State) (c : st.Choice) (f : Fresh q A→Fin n)
    (hf : f∈(policy e close).options st c) (u : Site n→ℕ) (l : ℕ) (F : e.Bits)
    (read : (((policy e close).code st c f).map (ArmLists.stamp u l))⊆F) :
    let v := (policy e close).witness st c f
    univ.map v.g=c.id.2.2.2 ∧ v.faces (h+1)⊆Mask.vertices e.full e.color ∧
    ∀ a : Arm q (h+1),v.row e.sw (.inr a)∈F.image (fun z=>z.2.1.2) \ e.forbidden := by
  let g := c.order e.rq
  change f∈options e st.context.1 g at hf
  change ((armCode e.sw g f).map (ArmLists.stamp u l))⊆F at read
  change let v := witness e g f; _
  intro v
  obtain ⟨vg,vf⟩ := witness_ok e hf
  have eqg : v.g=g := vg
  have eqf : v.f=f := vf
  obtain ⟨uncol,col⟩ := options_cert e hf
  obtain ⟨_,full,safe⟩ := (mem_uncoloured ..).mp uncol
  refine ⟨eqg ▸ c.order_root e.rq,?_,?_⟩
  · intro F fW
    obtain ⟨a,ha,rfl⟩ := mem_image.mp fW
    change a.image (place v.g v.f)∈Mask.vertices e.full e.color
    rw [eqg,eqf]
    exact mem_filter.mpr ⟨full a ha,_,col ⟨a,ha⟩⟩
  · intro a
    have visitArm : v.row e.sw (.inr a)=(e.sw.arm a).image (place g f) := by
      rw [Visit.row,map_eq_image]
      change (e.sw.arm a).image (place v.g v.f)=_
      rw [eqg,eqf]
    change v.row e.sw (.inr a)∈F.image (fun z=>z.2.1.2) \ e.forbidden
    rw [visitArm]
    have hr := read (mem_map.mpr ⟨_,mem_armCode e.sw g f a,rfl⟩)
    exact mem_sdiff.mpr ⟨mem_image_of_mem (fun z => z.2.1.2) hr,safe _ (mem_union_right _ (e.sw.arm_mem a))⟩

/-- A winning assignment advances the real services and a failed choice
advances none. This holds for either possible result of the closure. -/
theorem post_visits (st : State) (c : st.Choice) (u : Site n→ℕ) (L : ℕ) (bits : e.Bits) :
    let P := policy e close
    let win := ArmLists.winner u (P.options st c) (P.code st c) L bits
    let out := win.map (fun w => P.witness st c w.2)
    (postHistory e st.context.1 out).visits=st.context.1.visits++out.toList := by
  intro P win out
  cases h : win with
  | none => simp [out,h,postHistory]
  | some w =>
    have member := (ArmLists.winner_some h).2.1
    have hw := witness_ok e member
    let v := P.witness st c w.2
    have cert : v.f∈options e st.context.1 v.g := by
      change (witness e (c.order e.rq) w.2).f∈options e st.context.1 (witness e (c.order e.rq) w.2).g
      rw [hw.1,hw.2]
      exact member
    simpa only [out,h,Option.map_some,Option.toList_some] using (post_some e st.context.1 v cert).1

end DesignThresholds.Switch.Machine
