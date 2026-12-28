module

public import DesignThresholds.PartiteListMove
public import DesignThresholds.PartiteListEmbed

@[expose] public section

/-! Accounting for the two physical blocks appended per link occurrence.
Ridges and faces meeting the moving part see only their own current link
and the links in a single parent fiber. Omitted types see exactly twice the
sum of the original link loads. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset
open scoped Classical
variable {ι V : Type*} [Fintype ι] [Fintype V]

private theorem parent_assemble {R : Type*} [AddCommMonoid R] (i : ι) (p : V → V)
    (L : V → (Other i → V) → R) :
    pushBlocks (parentMap i p) (assemble i L) =
      assemble i (fun u z => ∑ a ∈ univ.filter (p · = u), L a z) := by
  funext v
  let split := Equiv.funSplitAt i V
  let rest (y : ι → V) (j : Other i) := y j
  let M (y : ι → V) (j : ι) := parentMap i p j (y j)
  have test (y : ι → V) : M y = v ↔ p (y i) = v i ∧ rest y = rest v := by
    rw [← split.apply_eq_iff_eq]
    change (M y i,rest (M y)) = (v i,rest v) ↔ _
    have same : rest (M y) = rest y := by funext j; simp [rest,M,parentMap,j.property]
    rw [same]
    simp [M,parentMap]
  let F (q : V × (Other i → V)) := if p q.1=v i ∧ q.2=rest v then L q.1 q.2 else 0
  change fiberSum M (assemble i L) v = _
  simp only [fiberSum,sum_filter]
  calc _ = ∑ q, F q := by
         apply Fintype.sum_equiv split
         intro y
         by_cases h : p (y i)=v i ∧ rest y=rest v
         · rw [ite_eq_left ((test y).mpr h)]
           exact (ite_eq_left h).symm
         · rw [ite_eq_right ((test y).not.mpr h)]
           exact (ite_eq_right h).symm
       _ = _ := by
         rw [Fintype.sum_prod_type]
         simp only [F,ite_and]
         change _ = ∑ a, if p a=v i then L a (rest v) else 0
         apply sum_congr rfl
         intro a _
         by_cases h : p a = v i <;> simp [h]

def offType (i : ι) (S : Finset (Other i)) := S.map (.subtype (fun j => j≠i))

def offAssign (i : ι) (S : Finset (Other i)) (u : offType i S → V) (j : S) :=
  u ⟨j.val.val,mem_map.mpr ⟨j.val,j.property,rfl⟩⟩

omit [Fintype ι] in
theorem absent (i : ι) (S : Finset (Other i)) : i ∉ offType i S := by
  intro h
  obtain ⟨j,_,eq⟩ := mem_map.mp h
  exact j.property eq

theorem off_assemble {R : Type*} [AddCommMonoid R] (i : ι) (L : V → (Other i → V) → R)
    (S : Finset (Other i)) (u : offType i S → V) :
    project (offType i S) (assemble i L) u = ∑ a, project S (L a) (offAssign i S u) := by
  let G (p : V × (Other i → V)) :=
    if (fun j : S => p.2 j)=offAssign i S u then L p.1 p.2 else 0
  have equiv (v : ι → V) : (fun j : offType i S => v j.val)=u ↔ (fun j : S => v j.val.val)=offAssign i S u := by
    constructor
    · exact fun h => congrArg (offAssign i S) h
    · intro h; funext j
      obtain ⟨w,hw,id⟩ := mem_map.mp j.property
      exact (congrArg v id.symm).trans ((congrFun h ⟨w,hw⟩).trans (congrArg u (Subtype.ext id)))
  unfold project
  simp only [sum_filter]
  calc _ = ∑ p,G p := by
         apply Fintype.sum_equiv (Equiv.funSplitAt i V)
         intro v
         by_cases h : (fun j : S => v j.val.val)=offAssign i S u
         · rw [ite_eq_left ((equiv v).mpr h)];exact (ite_eq_left h).symm
         · rw [ite_eq_right ((equiv v).not.mpr h)];exact (ite_eq_right h).symm
       _ = _ := by
         rw [Fintype.sum_prod_type]
         apply sum_congr rfl
         intro v _
         apply sum_congr (by ext; simp)
         intro z _
         by_cases h : (fun j : S => z j.val)=offAssign i S u <;> simp only [G,h,ite_true,ite_false]

/-- Exact load on a prescription containing the moving part. -/
theorem on_move (i : ι) (p : V → V) (L : V → (Other i → V) → ℕ)
    (S : Finset (Other i)) (a : V) (u : S → V) :
    project (upType i S) (moveList i p L) ((upEquiv i S).symm (a,u)) =
      project S (L a) u + ∑ v ∈ univ.filter (p · = a), project S (L v) u := by
  rw [moveList,project_add,parent_assemble,project_assemble,project_assemble]
  congr 1
  unfold project
  rw [sum_comm]

/-- Exact load on a prescription avoiding the moving part. -/
theorem off_move (i : ι) (p : V → V) (L : V → (Other i → V) → ℕ)
    (S : Finset (Other i)) (u : offType i S → V) :
    project (offType i S) (moveList i p L) u = 2 * ∑ v, project S (L v) (offAssign i S u) := by
  rw [moveList,project_add,project_push,push_untouched,off_assemble,two_mul]
  intro j hj
  have ne : j ≠ i := fun eq => absent i S (eq ▸ hj)
  simp [parentMap,ne]

end DesignThresholds.PartiteList
