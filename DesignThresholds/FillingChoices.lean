module

public import DesignThresholds.PhysicalListRows
public import DesignThresholds.OccurrenceCounts

@[expose] public section

/-! A signed filling selects at most one of the two choices at each list
occurrence. On each physical face, its selected positives and negatives
satisfy the exact terminal-count identity. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset Switch
open scoped Classical
variable {q r n : ℕ} [NeZero n]
local notation "Face" => Finset (Fin q×Fin n)

def faceCapacity (X : Finset Face) : Rows (Fin q) (Fin n) ℕ :=
  fun I u => if cell I u∈X then 1 else 0

def listBlock {L : (Fin q→Fin n)→ℕ} (t : UnitIndex L) := graph univ t.1

theorem through_cell {L : (Fin q→Fin n)→ℕ} (I : Finset (Fin q)) (u : I→Fin n) (t : UnitIndex L) :
    cell I u⊆listBlock t ↔ (fun i : I => t.1 i)=u := by
  have eq := cell_subset (subset_univ I) u (fun i => t.1 i)
  rw [cell_graph univ t.1] at eq
  exact eq

set_option maxHeartbeats 1000000 in
theorem choices_at_faces (X : Finset Face) (L : (Fin q→Fin n)→ℕ) (fills : Fills r (faceCapacity X) L)
    (Y : Finset Face) (sub : Y⊆X) (bal : Robust.Balanced q r n (fun e => if e∈Y then 1 else 0)) :
    ∃ pos neg : Finset (UnitIndex L), Disjoint pos neg ∧ ∀ e∈partite q n r,
      (pos.filter (fun t => e⊆listBlock t)).card=(neg.filter (fun t => e⊆listBlock t)).card+(if e∈Y then 1 else 0) := by
  let demand (e : Face) : ℕ := if e∈Y then 1 else 0
  let x (I : Finset (Fin q)) (u : I→Fin n) : ℤ := demand (cell I u)
  have bound (I : Finset (Fin q)) (_ : I.card=r) (u) : |x I u|≤faceCapacity X I u := by
    by_cases yes : cell I u∈Y
    · simp [x,demand,faceCapacity,yes,sub yes]
    · by_cases hx : cell I u∈X <;> simp [x,demand,faceCapacity,yes,hx]
  obtain ⟨w,small,fill⟩ := fills x (physical_compatible demand bal) bound
  obtain ⟨z,unit,sum⟩ := unit_signs L w small
  let P := univ.filter (fun t : UnitIndex L => z t=1)
  let M := univ.filter (fun t : UnitIndex L => z t= -1)
  refine ⟨P,M,disjoint_left.mpr (fun t hp hm => by
    have a := (mem_filter.mp hp).2;have b := (mem_filter.mp hm).2;change z t=1 at a;change z t= -1 at b;omega),?_⟩
  intro e legal
  let I := e.image Prod.fst
  obtain ⟨u,hu⟩ := cell_exists e legal I rfl
  have rank : I.card=r := (mem_partite.mp legal).2
  let blocks := univ.filter (fun b : Fin q→Fin n => (fun i : I => b i)=u)
  have eq (t : UnitIndex L) : e⊆listBlock t ↔ t.1∈blocks := by
    rw [←hu,through_cell];simp only [blocks,mem_filter,mem_univ,true_and]
  have occ := occurrence_sum (fun t : UnitIndex L => t.1) w z sum blocks
  have tally := sign_counts z unit P M (fun t => by simp [P]) (fun t => by simp [M]) (fun t => e⊆listBlock t)
  have count := fill I rank u
  have projectEq : (∑ b∈blocks,w b)=project I w u := by
    unfold project;apply sum_congr _ fun _ _ => rfl;ext b;simp [blocks]
  have atFace : (((P.filter (fun t => e⊆listBlock t)).card:ℤ)-(M.filter (fun t => e⊆listBlock t)).card)=demand e := by
    refine tally.trans (Eq.trans ?_ (occ.trans (projectEq.trans ?_)))
    · apply sum_congr rfl;intro t _;by_cases h : e⊆listBlock t <;> simp [h,(eq t).symm]
    · exact count.trans (congrArg (fun f => (demand f:ℤ)) hu)
  exact_mod_cast (sub_eq_iff_eq_add.mp atFace).trans (add_comm ..)

end DesignThresholds.PartiteList
