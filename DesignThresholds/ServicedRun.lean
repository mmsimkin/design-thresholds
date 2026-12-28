module

public import DesignThresholds.TerminalInstallation
public import DesignThresholds.OrdinarySources
public import DesignThresholds.MachineClosure
public import DesignThresholds.SwitchTrace
public import DesignThresholds.SwitchRootSafety

@[expose] public section

/-! Terminal preparation on the actual ordinary switch/closure machine and
the two pre-generated physical arrays. -/
noncomputable section
namespace DesignThresholds.Switch.Machine.ClosingSetup
open Finset Filter Cascade Shared Template.TopPlacement ReservePattern ReservePattern.OrdinaryDamage Precover
open scoped Classical
variable {h s n b M : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Zero A]

/-- Final physical state in the fixed number of pre-generated arm steps. -/
abbrev finalState {D : OrdinaryDamage (h+1+s) h n} {p : DynamicPlan (h+1+s) h b}
    (z : ClosingSetup D p) (e : Data (h+1+s) h n A)
    {original Y blocks : Finset (Site n)} {ε : ℝ}
    (large : p.order≤n) (pos : 0<ε) (small : ε≤p.tolerance) (scale : 1≤ε*n)
    (snap : Snapshot p original Y blocks ε) (R : Finset (Site n)) (mp : 0<M) (L : ℕ) (F : e.Bits) :=
  let initial := Snapshot.Control.start (W:=Visit (h+1+s) A n) (Z:=Fault n) snap
    (RoleHistory.start e.prepared,(R,(∅ : Finset (Site n)))) e.rq pos.le mp
  ((Snapshot.Control.Policy.machine (policy e z.callback) large pos small scale).run M L
    (M*(ordinary n (h+1)).card) (initial,fun _=>0) F).1

/-- Given a valid closed start, every nonrefused full run with low sampled
degrees realizes all precover inputs. This includes every simultaneous
divisible activation from the actually selected arm lists and role draw. -/
theorem nonrefused_installed (h s : ℕ) (hs : 0<s) {ρ ζ γ : ℝ} (dp : 0<ρ) (room : ζ<γ)
    (tiny : ζ≤terminalBeta (h+1) s ρ) :
    ∀ᶠ n : ℕ in atTop,∀ {b M L lam : ℕ} (D : OrdinaryDamage (h+1+s) h n)
      {p : DynamicPlan (h+1+s) h b} (z : ClosingSetup D p) (e : Data (h+1+s) h n A)
      {O : Set (Site n)} {m : Site n→ℕ} {μ ε : ℝ},
    D.ρ=ρ → 0<lam →
    Robust.Instance (ordinary n) {univ} (h+1+s) (h+1) lam n ζ O m e.forbidden →
    e.full=plus (h+1) O m lam → D.H⊆ordinary n (h+1) → D.defects=Robust.defects O (ordinary n (h+1)) m lam →
    initialHoles (ordinary n) O (h+1)⊆z.init → Mask.vertices e.full e.color∪D.defects⊆z.fixed →
    2^h*z.κ≤γ^(h+1+1) → 0≤z.η → z.η≤γ^(h+1+1) → 2*ρ≤γ → ζ+p.cap h*ε+2*μ≤γ →
    Disjoint (Mask.vertices e.full e.color) (D.H∩e.full) →
    (∀ C∈ordinary n h,(degree (Mask.vertices e.full e.color) C:ℝ)≤2*μ*n ∧ (degree (D.H∩e.full) C:ℝ)≤2*ρ*n) →
    ∀ {original Y blocks : Finset (Site n)} (snap : Snapshot p original Y blocks ε) (R : Finset (Site n))
      (large : p.order≤n) (pos : 0<ε) (small : ε≤p.tolerance) (scale : 1≤ε*n) (mp : 0<M)
      (H : Finset (Fin (Fintype.card (Role e.sw)) × Site n)) (F : e.Bits),
    let J := OrdinarySources.physical e.sw (Mask.ordinaryHost (h+1+s) (h+1) e.full e.forbidden e.color) (filter_subset ..)
    H⊆J.roles → F⊆J.experiment.unread M L (fun _=>0) → e.sample=OrdinarySources.decoded e.sw H →
    (∀ f∈ordinary n (h+1),(degree (allInstalled H F) f:ℝ)≤(n:ℝ)^(1/3:ℝ)) →
    z.Valid (Snapshot.Control.start (W:=Visit (h+1+s) A n) (Z:=Fault n) snap
      (RoleHistory.start e.prepared,(R,(∅ : Finset (Site n)))) e.rq pos.le mp) →
    (z.finalState e large pos small scale snap R mp L F).refused=none →
    Nonempty (Installed (h+1+s) (h+1) n ζ γ (terminalBeta (h+1) s ρ) O m e.forbidden (allInstalled H F)) := by
  filter_upwards [serviced_installation h s hs dp room tiny] with n finish
  intro b M L lam D p z e O m μ ε density mult data full rank defects first forbidden recordRoom damageNN
    damageRoom reserveRoom absorberRoom separated ridge original Y blocks snap R large pos small scale mp H F
    J roleSub armSub sampleEq sampledDegree valid nonrefused
  let last := z.finalState e large pos small scale snap R mp L F
  let init := Snapshot.Control.start (W:=Visit (h+1+s) A n) (Z:=Fault n) snap
    (RoleHistory.start e.prepared,(R,(∅ : Finset (Site n)))) e.rq pos.le mp
  have finalValid : z.Valid last := z.run_valid large pos small scale init valid mp (fun _=>0) L _ F
  obtain ⟨goodEq,xEq,fixedEq,_,_⟩ := finalValid.sync nonrefused
  have empty : ∅∉last.context.2.1 := by
    have good := last.snap.state.empty
    rw [goodEq] at good
    exact fun hit => good.2 _ hit Subset.rfl
  have trace := Machine.terminal e z.callback large pos small scale L snap (R,(∅:Finset (Site n))) mp F
  obtain ⟨idx,win⟩ := trace.2.resolve_left (not_not_intro nonrefused)
  have ban : Mask.vertices e.full e.color∪D.defects⊆last.snap.forbidden := by
    rw [fixedEq];exact forbidden.trans subset_union_left
  apply finish D density mult data rank defects (first.trans (initial_persists finalValid.archive.some.lower)) empty
    finalValid.closed z.kn recordRoom damageNN damageRoom reserveRoom
    (show Mask.vertices e.full e.color⊆plus (h+1) O m lam by rw [←full];exact filter_subset ..)
    (full ▸ separated) (full ▸ ridge) (OrdinarySources.allInstalled_rank J M L roleSub armSub) sampledDegree
    last.snap absorberRoom xEq goodEq ban last.context.1 idx (fun t => (win t).1)
  · intro t a
    exact OrdinarySources.sampled_arms H F e.forbidden ((win t).2 a)
  · intro i
    rw [sampleEq]
    exact OrdinarySources.sampled_roles e.sw _ _ (disjoint_left.mpr (fun _ hb => (mem_filter.mp hb).2.1)) H F i
  · intro B hb
    exact mem_ordinary.mp (mem_filter.mp hb).1
  · exact trace.1.used e

end DesignThresholds.Switch.Machine.ClosingSetup
