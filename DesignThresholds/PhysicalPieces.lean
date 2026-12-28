module

public import DesignThresholds.InstalledCopies

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Balance, size and old-label counts for the physical pieces to which
two-state absorbers will be attached. -/
noncomputable section
namespace DesignThresholds.PartiteList.Choices.PlacedCopies
open Finset PartiteLift Template.Copies
open scoped Classical
variable {q n r : ℕ} {T : Type} [Fintype T]
variable {rows : T→Finset (Physical q n)} {X : Finset (Physical q n)} {G : Network rows X} (z : PlacedCopies G r)

def piece (j : Piece G) := (members G j).biUnion z.copy
def pool := univ.biUnion z.copy

theorem piece_rank (j : Piece G) : z.piece j⊆partite q n r := by
  exact biUnion_subset.mpr fun a _ => z.legal a

theorem piece_balanced (blocks : ∀ t,∑ f∈rows t,indicator {f}∈balancedGroup q r n) (j : Piece G) :
    Robust.Balanced q r n (fun e => if e∈z.piece j then 1 else 0) := by
  have b := physical_piece_mem G (fun f => indicator {f}) (balancedGroup q r n) blocks
    (fun a => indicator (z.copy a)) z.congruent j
  apply (z_of_nat _).mp
  apply balanced_congr_rows b
  intro f _
  rw [Finset.sum_apply]
  rw [indicator_union (members G j) z.copy (fun i _ k _ ne => z.distinct i k ne)]
  simp [piece,indicator]

theorem piece_ground (d : ℕ) (width : ∀ j : Piece G,(members G j).card≤d) (j : Piece G) :
    ((z.piece j).biUnion id).card≤d*max 1 (copyWidth q r)*r := by
  have small : (z.piece j).card≤d*max 1 (copyWidth q r) :=
    (card_biUnion_le_card_mul _ _ _ (fun a _ => z.short a)).trans (Nat.mul_le_mul_right _ (width j))
  exact (card_biUnion_le_card_mul _ _ _ (fun e he => (mem_partite.mp (z.piece_rank j he)).1.le)).trans (Nat.mul_le_mul_right _ small)

private theorem live_pieces {A I V : Type} [Fintype A] [Fintype I] [DecidableEq V]
    (members : I→Finset A) (copy : A→Finset (Finset V))
    (distinct : ∀a b,a≠b → Disjoint (copy a) (copy b))
    (near : ∀ a : A,(univ.filter (fun i=>a∈members i)).card≤120)
    (C : Finset V) :
    (univ.filter (fun j => ∃e∈(members j).biUnion copy,C⊆e)).card≤120*degree (univ.biUnion copy) C := by
  let live := univ.filter (fun a=>∃e∈copy a,C⊆e)
  let pick (a : A) := if h : ∃e∈copy a,C⊆e then h.choose else ∅
  have chosen (a) (ha : a∈live) : pick a∈copy a ∧ C⊆pick a := by
    have yes := (mem_filter.mp ha).2;simpa only [pick,dite_eq_left yes] using yes.choose_spec
  have card : live.card≤degree (univ.biUnion copy) C := by
    exact card_le_card_of_injOn pick (fun a h => mem_filter.mpr ⟨mem_biUnion.mpr ⟨a,mem_univ _,(chosen a h).1⟩,(chosen a h).2⟩)
      (fun a ha b hb eq => by
        by_contra ne
        exact disjoint_left.mp (distinct a b ne) (chosen a ha).1 (eq ▸ (chosen b hb).1))
  let touch (a : A) := univ.filter (fun i=>a∈members i)
  have sub : univ.filter (fun j => ∃e∈(members j).biUnion copy,C⊆e)⊆live.biUnion touch := by
    intro j hj;obtain ⟨e,he,inc⟩ := (mem_filter.mp hj).2
    obtain ⟨a,inside,ha⟩ := mem_biUnion.mp he
    exact mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,e,ha,inc⟩,mem_filter.mpr ⟨mem_univ _,inside⟩⟩
  have first := card_le_card sub
  have second : (live.biUnion touch).card≤live.card*120 := card_biUnion_le_card_mul live touch 120 (fun a _=>near a)
  have third : live.card*120≤120*degree (univ.biUnion copy) C := (Nat.mul_le_mul_right 120 card).trans_eq (mul_comm ..)
  exact Nat.le_trans first (Nat.le_trans second third)

theorem source_pieces (near : ∀ a : Atom G,(univ.filter (fun j => a∈members G j)).card≤120)
    (C : Physical q n) :
    (univ.filter (fun j => ∃ e∈z.piece j,C⊆e)).card≤120*degree z.pool C := by
  have price := @live_pieces (Atom G) (Piece G) _ _ _ _ (members G) z.copy z.distinct (fun a=>by
    convert near a using 1
    congr 1
    ext i
    simp only [mem_filter,mem_univ,true_and]) C
  exact price

end DesignThresholds.PartiteList.Choices.PlacedCopies
