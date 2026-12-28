module

public import DesignThresholds.PartiteCurrent
public import DesignThresholds.PartiteArmRun
public import DesignThresholds.PartiteClosureRepair
public import DesignThresholds.RankOneArmMachine

@[expose] public section

/-! Eligibility of every pending physical ticket in a closed partite state.
The order on its transversal block uses its actual part labels. -/
noncomputable section
namespace DesignThresholds.PartiteLift.LocalState
open Finset Bulk.Partite ReservePattern ReservePattern.PartiteDamage Cascade Switch Shared
open scoped Classical
variable {q h n b N lam : ℕ} {p : PlacementPlan q h b} {D : PartiteDamage q h n}
variable {orig Y blocks fixed R T : Finset (Physical q n)} {ε κ χ η ζ : ℝ}
variable (s : LocalState p orig Y blocks (D.remaining R T) (fixed∪T) (terminalGood (h+1) R) ε)

theorem ticket_conditions (rq : h+1≤q)
    (serve : ∀L⊆orig,Flat.admissible q (h+1) n L →
      ∃chosen⊆blocks,Matching (powersetCard (h+1)) chosen ∧ covered (powersetCard (h+1)) chosen=L∪Y)
    {O : Set (Physical q n)} {m : Physical q n→ℕ} {Z : Finset (Physical q n)}
    (host : Robust.Instance (partite q n) (Robust.partClasses q n) q (h+1) lam n ζ O m Z)
    (initial : initialHoles (partite q n) O (h+1)⊆R) (irreg : Robust.defects O (partite q n (h+1)) m lam ⊆fixed)
    (regular : orig⊆full (h+1) O m lam) {overloaded : Physical q n→Prop}
    (closed : (D.rule T overloaded κ χ η).closed R) {t : Flat.Ticket q n} (issued : t∈s.tickets) :
    t.2.2∈partite q n q ∧ t.2.2.powersetCard (h+1) ⊆ full (h+1) O m lam ∧
      Disjoint (t.2.2.powersetCard (h+1)) T ∧ ∀S⊆t.2.2,S.card<h+1 → ¬overloaded S := by
  obtain ⟨pack,blocksRank,facesRank,safe⟩ := s.current rq serve
  have legal := blocksRank t issued
  have good (f) (face : f∈t.2.2.powersetCard (h+1)) :
      Robust.GoodFace (terminalGood (h+1) R) f ∧ f∉T := by
    rcases mem_union.mp (pack.supported t issued face) with extra|live
    · exact ⟨(safe f extra).1,fun used=>(safe f extra).2 (mem_union_right _ used)⟩
    · exact ⟨s.actualGood f live,(mem_filter.mp live).2.2.1⟩
  refine ⟨legal,?_,disjoint_left.mpr (fun _ hf=>(good _ hf).2),?_⟩
  · intro f hf
    rcases mem_union.mp (pack.supported t issued hf) with ex|live
    · have trans := facesRank ex
      have initialGood : Robust.GoodFace O f := by
        intro C sub
        obtain ⟨sz,rank,sur⟩ := (good f hf).1 C sub
        exact (initial_survives host.downward sz (fun B inside=>Bulk.Partite.downward rank inside)).mp
          (fun B member=>sur B (initial member))
      exact mem_filter.mpr ⟨trans,initialGood,by_contra (fun ne=>(safe f ex).2
        (mem_union_left _ (irreg (mem_filter.mpr ⟨trans,initialGood,ne⟩))))⟩
    · exact regular (s.inside live)
  · intro S sub small
    obtain ⟨f,inc,part,size⟩ := exists_subsuperset_card_eq sub small.le (rq.trans_eq (mem_partite.mp legal).1.symm)
    have ready := (good f (mem_powersetCard.mpr ⟨part,size⟩)).1 S
      (Finset.ssubset_iff_subset_ne.mpr ⟨inc,fun eq=>by rw [eq,size] at small;omega⟩)
    exact ((D.rule T overloaded κ χ η).after_closure closed S (by omega) ready.2.2).2.1

end DesignThresholds.PartiteLift.LocalState
