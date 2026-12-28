module

public import DesignThresholds.FillingList
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

/-! The signed link at a fixed part and current label in Appendix A.3. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset
open scoped Classical
variable {ι V R : Type*} [Fintype ι] [Fintype V]

abbrev Other {ι : Type*} (i : ι) := {j : ι // j ≠ i}
def upType (i : ι) (S : Finset (Other i)) : Finset ι := insert i (S.map (.subtype _))
def downType (i : ι) (S : Finset ι) : Finset (Other i) := univ.filter (fun j => j.val ∈ S)

omit [Fintype ι] in
theorem in_up {i : ι} {S : Finset (Other i)} (j : Other i) : j.val ∈ upType i S ↔ j ∈ S := by
  simp [upType,j.property]

theorem down_up (i : ι) (S : Finset (Other i)) : downType i (upType i S) = S := by
  ext j; simp [downType,in_up]

theorem up_down {i : ι} {S : Finset ι} (hi : i ∈ S) : upType i (downType i S) = S := by
  ext j
  by_cases eq : j=i
  · simp [eq,upType,hi]
  · exact (in_up (S := downType i S) ⟨j,eq⟩).trans (by simp [downType])

omit [Fintype ι] in
theorem up_card (i : ι) (S : Finset (Other i)) : (upType i S).card = S.card+1 := by
  have notin : i ∉ S.map (.subtype (fun j => j≠i)) := by
    rintro hi
    obtain ⟨j,_,eq⟩ := mem_map.mp hi
    exact j.property eq
  simp [upType,notin]

omit [Fintype ι] in
theorem up_mono {i : ι} {S T : Finset (Other i)} (h : S ⊆ T) : upType i S ⊆ upType i T :=
  insert_subset_insert i (map_subset_map.mpr h)

def upEquiv (i : ι) (S : Finset (Other i)) : (upType i S → V) ≃ V × (S → V) where
  toFun v := (v ⟨i,mem_insert_self ..⟩, fun j => v ⟨j.val.val,(in_up j.val).mpr j.property⟩)
  invFun p j := if h : j.val = i then p.1 else p.2 ⟨⟨j.val,h⟩,(in_up (S := S) ⟨j.val,h⟩).mp j.property⟩
  left_inv v := by
    funext j
    dsimp only
    split_ifs with h
    · exact congrArg v (Subtype.ext h.symm)
    · rfl
  right_inv := by
    rintro ⟨u,v⟩
    apply Prod.ext
    · simp
    · funext j
      simp [j.val.property]

def linkRows (i : ι) (u : V) (x : Rows ι V R) : Rows (Other i) V R :=
  fun S v => x (upType i S) ((upEquiv i S).symm (u,v))

omit [Fintype ι] [Fintype V] in
theorem up_restrict {i : ι} {S T : Finset (Other i)} (h : S ⊆ T) (u : V) (v : T → V) :
    restrict (up_mono h) ((upEquiv i T).symm (u,v)) =
      (upEquiv i S).symm (u,restrict h v) := by
  funext j
  by_cases eq : j.val = i <;> simp [upEquiv,restrict,eq]

omit [Fintype ι] in
theorem marginal_link [AddCommMonoid R] (i : ι) (u : V) (x : Rows ι V R)
    {S T : Finset (Other i)} (h : S ⊆ T) (v : S → V) :
    marginal h (linkRows i u x T) v =
      marginal (up_mono h) (x (upType i T)) ((upEquiv i S).symm (u,v)) := by
  unfold marginal
  simp only [sum_filter]
  symm
  let g (p : V × (T → V)) := if p.1=u ∧ restrict h p.2=v then x (upType i T) ((upEquiv i T).symm p) else 0
  calc _ = ∑ p, g p := by
         apply Fintype.sum_equiv (upEquiv i T)
         intro y
         obtain ⟨⟨w,z⟩,rfl⟩ := (upEquiv i T).symm.surjective y
         simp [g,up_restrict,h,Prod.mk.injEq]
       _ = _ := by
         rw [Fintype.sum_prod_type_right]
         simp [g,linkRows,ite_and]
         exact sum_congr (by ext; simp) fun z _ => by by_cases e : restrict h z = v <;> simp only [e,ite_true,ite_false]

omit [Fintype ι] in
theorem compatible_link {r : ℕ} [AddCommMonoid R] (i : ι) (u : V) (x : Rows ι V R)
    (balanced : Compatible (r+1) x) : Compatible r (linkRows i u x) := by
  intro A B ac bc S sa sb v
  rw [marginal_link,marginal_link]
  exact balanced _ _ (by rw [up_card,ac]) (by rw [up_card,bc]) _ _ _ _

def assemble (i : ι) (g : V → (Other i → V) → R) (v : ι → V) :=
  g (v i) (fun j => v j)

theorem project_assemble [AddCommMonoid R] (i : ι) (g : V → (Other i → V) → R)
    (S : Finset (Other i)) (u : V) (v : S → V) :
    project (upType i S) (assemble i g) ((upEquiv i S).symm (u,v)) = project S (g u) v := by
  unfold project
  simp only [sum_filter]
  let G (p : V × (Other i → V)) := if p.1=u ∧ (fun k : S => p.2 k)=v then g p.1 p.2 else 0
  calc _ = ∑ p, G p := by
         apply Fintype.sum_equiv (Equiv.funSplitAt i V)
         intro z
         have eq : (fun j : upType i S => z j.val) = (upEquiv i S).symm (u,v) ↔
             z i=u ∧ (fun k : S => z k.val.val)=v := by
           rw [← Equiv.apply_eq_iff_eq (upEquiv i S),Equiv.apply_symm_apply]
           exact Iff.of_eq (Prod.mk.injEq ..)
         by_cases h : z i=u ∧ (fun k : S => z k.val.val)=v
         · simp only [eq.mpr h,ite_true]; exact (ite_eq_left h).symm
         · simp only [eq.not.mpr h,ite_false]; exact (ite_eq_right h).symm
       _ = _ := by
         rw [Fintype.sum_prod_type_right]
         simp [G,ite_and]
         exact sum_congr (by ext; simp) fun z _ => by
           by_cases e : (fun k : S => z k.val)=v <;> simp only [e,ite_true,ite_false]

end DesignThresholds.PartiteList
