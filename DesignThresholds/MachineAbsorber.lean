module

public import DesignThresholds.SwitchTrace

@[expose] public section

/-! The physical absorber on the actual final switch-machine trace. -/
noncomputable section
namespace DesignThresholds.Switch.Machine
open Finset Shared RefinedAbsorption Template.TopPlacement
open scoped Classical
variable {q h n b M : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Zero A]
variable (e : Data q h n A)
variable {p : DynamicPlan q h b} {original Y blocks : Finset (Site n)} {ε : ℝ} {G Z : Type*}
variable (close : Closure e p original Y blocks ε M G Z)
variable (large : p.order≤n) (pos : 0<ε) (small : ε≤p.tolerance) (scale : 1≤ε*n)
local notation "D" => (Snapshot.Control.Policy.machine (policy e close) large pos small scale)

def sampledLayers (F : e.Bits) := e.sample.image Prod.snd ∪ F.image (fun z=>z.2.1.2)

/-- Upon termination without a closure refusal, the concrete union of the
tagged role sample and the arm sample contains decompositions for all divisible
leftovers. The absorbing set uses only the current template and the physical
mask, and the same set works for every leftover. -/
theorem terminal_absorber (L : ℕ) (snap : Snapshot p original Y blocks ε) (g : G) (mp : 0<M) (F : e.Bits) :
    let initial := Snapshot.Control.start (W:=Visit q A n) (Z:=Z) snap (RoleHistory.start e.prepared,g) e.rq pos.le mp
    let final := ((D).run M L (M*(ordinary n (h+1)).card) (initial,fun _=>0) F).1
    let A₀ := final.snap.used.biUnion final.snap.state.absorbers.extra ∪ Y.biUnion final.snap.state.copies.copy
    final.refused=none → Mask.vertices e.full e.color⊆final.snap.forbidden →
    ∃ absorber,Disjoint absorber final.snap.X ∧ absorber⊆A₀∪Mask.vertices e.full e.color ∧
      ∀ leftovers⊆final.snap.X, IsDivisible q (h+1) leftovers →
        ∃ B⊆sampledLayers e F \ e.forbidden,IsDecomposition q (h+1) (absorber∪leftovers) B := by
  intro initial final A₀ running banned
  obtain ⟨trace,done⟩ := terminal e close large pos small scale L snap g mp F
  obtain ⟨ix,cert⟩ := done.resolve_left (not_ne_iff.mpr running)
  obtain ⟨template,legal,_⟩ := final.snap.state.current e.rq
  change PhysicalOrdinary _ _ _ final.snap.X A₀ final.snap.state.tickets at template
  change ∀ f∈A₀,_ at legal
  have liveLegal (f : Site n) (hf : f∈final.snap.X) :=
    final.snap.state.copies.system.allowed f (mem_union_left _ hf) f (by
      rw [final.snap.state.copies.system.identity f hf]; exact mem_singleton_self _)
  have apart : Disjoint (A₀∪final.snap.X) (Mask.vertices e.full e.color) := by
    apply disjoint_left.mpr
    intro f hf hm
    rcases mem_union.mp hf with ha|hx
    · exact (legal f ha).2.1 (banned hm)
    · exact (liveLegal f hx).2.1 (banned hm)
  refine ⟨_,final.context.1.template_absorber final.snap.state.tickets ix A₀ final.snap.X
    (Mask.vertices e.full e.color) (sampledLayers e F) e.forbidden _ template
    (fun i=>(cert i).1) ?_ ?_ ?_ ?_ trace.used apart⟩
  · intro i a
    obtain ⟨inSample,off⟩ := mem_sdiff.mp ((cert i).2 a)
    exact mem_sdiff.mpr ⟨mem_union_right _ inSample,off⟩
  · intro i B hb
    simp only [roleSample, mem_filter] at hb
    obtain ⟨host,draw⟩ := hb
    exact mem_sdiff.mpr ⟨mem_union_left _ (mem_image_of_mem Prod.snd draw),(mem_filter.mp host).2.1⟩
  · exact fun B hb => mem_ordinary.mp (mem_filter.mp hb).1
  · exact fun f hf => mem_ordinary.mpr (liveLegal f hf).1

end DesignThresholds.Switch.Machine
