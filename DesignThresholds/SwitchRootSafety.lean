module

public import DesignThresholds.SwitchSupply
public import DesignThresholds.ClosureRepair
public import DesignThresholds.ClosingOverload

@[expose] public section

/-! Eligibility of physical tickets in a closed live complex. -/
noncomputable section
namespace DesignThresholds.Switch.Machine
open Finset Cascade ReservePattern ReservePattern.OrdinaryDamage Template.TopPlacement
open scoped Classical

theorem initial_persists {V : Type*} [DecidableEq V] {initial R : Finset (Finset V)} {cap : ℝ}
    (run : LowerRecordRun initial cap R) : initial⊆R := by
  induction run with
  | start => exact Subset.rfl
  | add S _ _ old => exact old.trans (subset_insert ..)

variable {q h n b : ℕ} {p : DynamicPlan q h b} {original Y blocks : Finset (Site n)} {ε : ℝ}

theorem ticket_legal (snap : Snapshot p original Y blocks ε) (rq : h+1≤q)
    {t : Ticket n} (ht : t∈snap.state.tickets) {f : Site n} (face : f∈t.2.2.powersetCard (h+1)) :
    f.card=h+1 ∧ f∉snap.forbidden ∧ ∀ C⊆f,C.card≤h → snap.good C := by
  have current := snap.state.current rq
  rcases mem_union.mp (current.1.supported t ht face) with extra|live
  · exact current.2.1 f extra
  · exact snap.state.copies.system.allowed f (mem_union_left _ live) f (by
      rw [snap.state.copies.system.identity f live]
      exact mem_singleton_self _)

/-- The initial holes describe every original lower face. Every lower subset of a
ticket extends to a physical root face of that ticket, so it is still live
after the batch. This also applies to the empty root subset at rank one. -/
theorem ticket_safe (snap : Snapshot p original Y blocks ε) (rq : h+1≤q)
    {O : Set (Site n)} {m : Site n→ℕ} {lam : ℕ} {R : Finset (Site n)} {overloaded : Site n→Prop}
    (down : ∀ I∈O,∀ S⊆I,S∈O) (init : initialHoles (ordinary n) O (h+1)⊆R)
    (defect : Robust.defects O (ordinary n (h+1)) m lam ⊆ snap.forbidden)
    (good : snap.good=liveComplex h R) (closed : ∀ S,S.card≤h → Survives R S → ¬overloaded S)
    {t : Ticket n} (ht : t∈snap.state.tickets) :
    t.2.2.powersetCard (h+1)⊆plus (h+1) O m lam ∧ ∀ S⊆t.2.2,S.card<h+1 → ¬overloaded S := by
  constructor
  · intro f hf
    obtain ⟨rk,free,all⟩ := ticket_legal snap rq ht hf
    have originalGood : Robust.GoodFace O f := by
      intro I sub
      have small := (card_lt_card sub).trans_eq rk
      have live := all I sub.subset (by omega)
      rw [good] at live
      exact (initial_survives down small (fun _ _ => mem_ordinary.mpr rfl)).mp
        (fun B hb => live.2 B (init hb))
    refine mem_filter.mpr ⟨mem_ordinary.mpr rk,originalGood,?_⟩
    by_contra irregular
    exact free (defect (mem_filter.mpr ⟨mem_ordinary.mpr rk,originalGood,irregular⟩))
  · intro S sub small
    have sz := (snap.state.current rq).1.uniform t ht
    obtain ⟨f,inc,part,rk⟩ := exists_subsuperset_card_eq sub small.le (sz ▸ rq)
    have live := (ticket_legal snap rq ht (mem_powersetCard.mpr ⟨part,rk⟩)).2.2 S inc (by omega)
    rw [good] at live
    exact closed S live.1 live.2

end DesignThresholds.Switch.Machine
