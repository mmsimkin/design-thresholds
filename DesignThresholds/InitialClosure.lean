module

public import DesignThresholds.MachineClosure
public import DesignThresholds.MaskTemplate
public import DesignThresholds.PhysicalCascade

@[expose] public section

/-! Close the initial role residuals and repair the template before querying
the first arm bit. Both the initial good complex and the physical reserve
are synchronized with the same persistent archive. -/
noncomputable section
namespace DesignThresholds.Switch.Machine.ClosingSetup
open Finset Cascade ReservePattern ReservePattern.OrdinaryDamage Template.TopPlacement
open scoped Classical
variable {q h n b M : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Zero A]
variable {D : OrdinaryDamage q h n} {p : DynamicPlan q h b} (z : ClosingSetup D p) (e : Data q h n A)
variable {original Y blocks : Finset (Site n)} {ε : ℝ}

theorem first_state (s : Snapshot p original Y blocks ε) (large : p.order≤n) (pos : 0<ε)
    (small : ε≤p.tolerance) (scale : 1≤ε*n) (mp : 0<M) (ranks : ∀ C∈z.init,C.card≤h)
    (good : s.good=liveComplex h z.init) (reserve : s.X=D.remaining z.init ∅) (ban : s.forbidden=z.fixed)
    (exclude : ∀ R,Archive D z.κ z.χ z.η z.init R ∅ ((RoleHistory.start e.prepared).over z.σ) → ∅∉R) :
    ∃ snap : Snapshot p original Y blocks ε, ∃ R : Finset (Site n),
      z.Valid (Snapshot.Control.start snap (RoleHistory.start e.prepared,(R,∅)) e.rq pos.le mp) := by
  let start := RoleHistory.start e.prepared
  let arc := Archive.start D z.κ z.χ z.η z.init (start.over z.σ) ranks
  obtain ⟨R,archive,closed,cases'⟩ := closed_batch arc s z.fixed ∅ ∅ (start.over z.σ) (fun _ => id)
    (by simp) (empty_subset _) good reserve (by simpa using ban) z.cap z.kn z.scale z.lower z.lowRoom z.topRoom
  simp only [union_empty] at archive closed cases'
  obtain ⟨d,_,ret,_,well,same,fixed⟩ := cases'.resolve_left (exclude R archive.some)
  let snap := d.advance large pos small scale
  exact ⟨snap,R,z.start_valid (e:=e) snap start rfl R mp pos.le archive closed well same fixed⟩

end DesignThresholds.Switch.Machine.ClosingSetup
