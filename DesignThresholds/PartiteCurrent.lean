module

public import DesignThresholds.PartiteFlatTransport
public import DesignThresholds.PartiteLocalState

@[expose] public section

/-! The current partite template on its actual subset of the initial
reserve. Its auxiliary and ticket incidence estimates follow from the
three placed levels and apply after every successful repair. -/
noncomputable section
namespace DesignThresholds.PartiteLift
open Finset Shared Template Template.TopPlacement Template.Signed Replacement
open scoped Classical
variable {q h n mult : ℕ} {p : PlacementPlan q h mult} {ε : ℝ}
variable {original Y blocks live ban : Finset (Physical q n)} {G : Set (Physical q n)}

theorem StaticGeometry.packing (geo : StaticGeometry q h n mult original Y blocks ε)
    (serve : ∀L⊆original,Flat.admissible q (h+1) n L →
      ∃chosen⊆blocks,Matching (powersetCard (h+1)) chosen ∧ covered (powersetCard (h+1)) chosen=L∪Y) :
    AbstractPacking (h+1) mult original Y blocks (Flat.admissible q (h+1) n) := by
  refine ⟨fun _ hf=>(mem_partite.mp (geo.originalRank hf)).1,geo.disjoint,geo.boundaries,?_,serve⟩
  intro f hf
  have rank := union_subset geo.originalRank geo.extraRank hf
  simpa only [mem_powersetCard,(mem_partite.mp rank).1,and_true] using! geo.sharing f rank

namespace LocalState
variable (s : LocalState p original Y blocks live ban G ε)

def sites (_s : LocalState p original Y blocks live ban G ε) := PartiteLift.eligible h blocks original live
def auxiliary := Flat.aux s.sites Y s.copies s.absorber
def tickets := Flat.tickets s.sites s.absorber

theorem current (rq : h+1≤q)
    (serve : ∀L⊆original,Flat.admissible q (h+1) n L →
      ∃chosen⊆blocks,Matching (powersetCard (h+1)) chosen ∧ covered (powersetCard (h+1)) chosen=L∪Y) :
    PhysicalPacking q (h+1) (2*max 1 mult) live s.auxiliary s.tickets (Flat.admissible q (h+1) n) ∧
      (∀i∈s.tickets,i.2.2∈partite q n q) ∧ s.auxiliary⊆partite q n (h+1) ∧
      (∀f∈s.auxiliary,Robust.GoodFace G f ∧ f∉ban) :=
  Flat.transport rq (s.geo.packing serve) s.inside s.copyState s.absState

theorem support_degree (rq : h+1<q) (large : p.N≤n) (ep : 0<ε) (scale : 1≤ε*n)
    (S : Physical q n) (small : S.card≤h) :
    (degree (s.auxiliary∪live) S:ℝ)≤(p.A+p.absL S.card)*ε*(n:ℝ)^(h+1-S.card) := by
  obtain ⟨_,charge,poolCap⟩ := p.piece_bounds s.geo rq large ep scale s.inside s.actualGood s.saved s.copyState subset_union_right
  have abs := s.absState.load p.absorbers (p.large.2.2.trans large) scale ep.le charge S small
  simp only [copyOccurrences,degree_levelOccurrences _ _ _ _ _ (empty_subset _),degree,filter_empty,card_empty,
    zero_add,Nat.cast_sum] at abs
  have eq : s.auxiliary∪live=pool live Y s.copies∪s.sites.biUnion (fun Q=>(s.absorber Q).extra) := by
    simp only [auxiliary,Flat.aux,pool,union_comm,union_assoc]
  rw [eq]
  have sum := Nat.cast_le (α:=ℝ).mpr (pool_degree (pool live Y s.copies) s.sites (fun Q=>(s.absorber Q).extra) S)
  push_cast at sum
  have same (Q) (mem : Q∈s.sites) := family_degree (s.absorber Q).extra (s.absState.records Q mem).rank S
  rw [sum_congr rfl (fun Q mem=>congrArg (fun x : ℕ=>(x:ℝ)) (same Q mem).symm)] at sum
  exact (sum.trans (add_le_add (poolCap S small) abs)).trans_eq (by ring)

theorem ticket_degree (rq : h+1<q) (large : p.N≤n) (ep : 0<ε) (scale : 1≤ε*n)
    (serve : ∀L⊆original,Flat.admissible q (h+1) n L →
      ∃chosen⊆blocks,Matching (powersetCard (h+1)) chosen ∧ covered (powersetCard (h+1)) chosen=L∪Y)
    (S : Physical q n) (small : S.card≤h) :
    ((s.tickets.filter (fun i=>S⊆i.2.2)).card:ℝ)≤
      (2*max 1 mult:ℕ)*((p.A+p.absL S.card)*ε*(n:ℝ)^(h+1-S.card)) := by
  have h := Nat.cast_le (α:=ℝ).mpr ((s.current rq.le serve).1.lower_load S (by omega))
  rw [Nat.cast_mul,mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_left (s.support_degree rq large ep scale S small) (Nat.cast_nonneg _))

end LocalState
end DesignThresholds.PartiteLift
