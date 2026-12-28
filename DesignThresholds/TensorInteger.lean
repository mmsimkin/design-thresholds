module

public import DesignThresholds.TensorPaths

@[expose] public section

/-! An integral particular solution for arbitrary zero marginals. The path
coefficients depend on their vertex only in the edge coordinates. Therefore
all inadmissible columns have zero coefficient before they are removed. -/
noncomputable section
namespace DesignThresholds.PartiteBox.Tensor
open Finset Matrix
open scoped Classical
variable {ι E V : Type*} [Fintype ι] [Fintype E] [Fintype V]
variable {ends : E→V×V} {base : V} (p : Paths ends base)

def pathLift (x : (ι→V)→ℤ) (c : ι→E⊕V) : ℤ := ∑ u,x u*∏ i,p.coeff (u i) (c i)

theorem pathLift_excluded (x : (ι→V)→ℤ) (earlier : Finset (Finset ι)) (zero : ZeroProjections earlier x)
    (c : ι→E⊕V) (bad : ¬Admissible earlier (axes c)) : pathLift p x c=0 := by
  simp only [Admissible,not_forall,not_not,exists_prop] at bad
  obtain ⟨J,hJ,sub⟩ := bad
  let key (u : ι→V) (i : J) := u i
  let g (u : ι→V) := ∏ i,p.coeff (u i) (c i)
  change (∑ u,x u*g u)=0
  rw [←sum_fiberwise univ key]
  apply sum_eq_zero
  intro w _
  let F := univ.filter (fun u => key u=w)
  by_cases empty : F=∅
  · change (∑ u∈F,_)=_
    rw [empty,sum_empty]
  obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr empty
  have same (u : ι→V) (hu : u∈F) : g u=g v := by
    apply prod_congr rfl
    intro i _
    cases hc : c i with
    | inr t => rfl
    | inl e =>
      have hi : i∈axes c := by simp [axes,hc]
      have eq := congrFun ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm) ⟨i,sub hi⟩
      change u i=v i at eq
      rw [eq]
  change (∑ u∈F, x u*g u)=0
  calc
    _ = (∑ u∈F,x u)*g v := by rw [sum_mul]; exact sum_congr rfl fun u hu => by rw [same u hu]
    _ = 0 := by rw [show (∑ u∈F,x u)=0 from zero J hJ w,zero_mul]

theorem pathLift_resolve (x : (ι→V)→ℤ) (v : ι→V) :
    ∑ c : ι→E⊕V,(∏ i,entry ends (v i) (c i))*pathLift p x c=x v := by
  unfold pathLift
  simp_rw [mul_sum]
  rw [sum_comm]
  have contract (u : ι→V) :
      ∑ c : ι→E⊕V,(∏ i,entry ends (v i) (c i))*(x u*∏ i,p.coeff (u i) (c i))=
        x u*(if u=v then 1 else 0) := by
    rw [mul_ite,mul_one,mul_zero]
    calc
      _ = x u * ∑ c : ι→E⊕V,∏ i,entry ends (v i) (c i)*p.coeff (u i) (c i) := by
        rw [mul_sum];apply sum_congr rfl;intro c _;rw [prod_mul_distrib];ring
      _ = _ := by
        rw [←Fintype.prod_sum (fun i (c : E⊕V) => entry ends (v i) c*p.coeff (u i) c)]
        simp only [p.resolve,Fintype.prod_ite_zero,prod_const_one]
        simp [funext_iff,mul_ite]
  simp_rw [contract]
  simp [mul_ite]

include p in
/-- Integer solution on the actual concatenation of admissible box columns. -/
theorem integer_solution (earlier : Finset (Finset ι)) (x : (ι→V)→ℤ) (zero : ZeroProjections earlier x) :
    ∃ y : Column V E earlier→ℤ,(matrix ends earlier).mulVec y=x := by
  refine ⟨fun c => pathLift p x c.val,?_⟩
  funext v
  let good := univ.filter (fun c : ι→E⊕V => Admissible earlier (axes c))
  let cost (c : ι→E⊕V) := (∏ i,entry ends (v i) (c i))*pathLift p x c
  change (∑ c : Column V E earlier,cost c)=x v
  rw [←sum_subtype good (p:=fun c : ι→E⊕V => Admissible earlier (axes c)) (fun c => by simp [good]) cost]
  calc
    _ = ∑ c,cost c := sum_subset (subset_univ _) (fun c _ hc => by
      have bad : ¬Admissible earlier (axes c) := fun h => hc (mem_filter.mpr ⟨mem_univ _,h⟩)
      simp [cost,pathLift_excluded p x earlier zero c bad])
    _ = x v := pathLift_resolve p x v

end DesignThresholds.PartiteBox.Tensor
