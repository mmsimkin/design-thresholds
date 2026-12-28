module

public import DesignThresholds.BulkCountRates
public import DesignThresholds.LowerTail

@[expose] public section

/-! A pinned path can be exposed in the arrival sample before checking low
core degrees. The exponential bound below retains the exact path probability.
The core and late-arrival flags may be dependent at the same block. -/
noncomputable section
namespace DesignThresholds.Process
open Finset Bulk.Product
open scoped Classical
variable {E : Type} [Fintype E] [DecidableEq E] {Ω : E→Type} [∀i,Fintype (Ω i)]

theorem cylinder_count_tilt (L : Law Ω) (J U : Finset E) (separate : Disjoint J U)
    (allow hit : ∀i,Finset (Ω i)) (t z : ℝ) :
    prob L (fun x => cylinder J allow x ∧ t*z≤t*((U∩sampled hit x).card:ℝ)) ≤
    cylinderMass L J allow * Real.exp ((Real.exp t-1)*(∑ i∈U,∑ o∈hit i,L.p i o)-t*z) := by
  let a (i : E) (o : Ω i) := if i∈J then (if o∈allow i then L.p i o else 0) else
    L.p i o*Real.exp (if i∈U ∧ o∈hit i then t else 0)
  have non (i o) : 0≤a i o := by unfold a;split_ifs <;> first | exact le_rfl | exact L.nonneg .. | exact mul_nonneg (L.nonneg ..) (Real.exp_pos _).le
  have point (x : ∀i,Ω i) :
      (@ite ℝ (cylinder J allow x ∧ t*z≤t*((U∩sampled hit x).card:ℝ)) (Classical.propDecidable _)
         (∏i,L.p i (x i)) 0)*Real.exp (t*z) ≤ ∏i,a i (x i) := by
    by_cases event : cylinder J allow x ∧ t*z≤t*((U∩sampled hit x).card:ℝ)
    · rw [ite_eq_left event]
      apply (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr event.2) (prod_nonneg fun i _ => L.nonneg ..)).trans_eq
      have cnt : t*((U∩sampled hit x).card:ℝ)=∑i,if i∈U ∧ x i∈hit i then t else 0 := by
        have eq : univ.filter (fun i => i∈U ∧ x i∈hit i) = U∩sampled hit x := by ext i;simp [sampled]
        rw [←sum_filter,eq,sum_const,nsmul_eq_mul,mul_comm]
      rw [cnt,Real.exp_sum,←prod_mul_distrib]
      apply prod_congr rfl;intro i _
      by_cases pinned : i∈J
      · have out : i∉U := fun h => disjoint_left.mp separate pinned h
        simp [a,pinned,event.1 i pinned,out]
      · simp [a,pinned]
    · simp only [ite_eq_right event,zero_mul];exact prod_nonneg (fun i _ => non i _)
  have total := sum_le_sum (fun x (_ : x∈univ) => point x)
  rw [←sum_mul,←Fintype.prod_sum] at total
  have each (i : E) : (∑o,a i o) ≤
      (if i∈J then ∑o∈allow i,L.p i o else 1) *
      Real.exp (if i∈U then (Real.exp t-1)*(∑o∈hit i,L.p i o) else 0) := by
    by_cases pinned : i∈J
    · have out : i∉U := fun h => disjoint_left.mp separate pinned h
      simp [a,pinned,out]
    · by_cases here : i∈U
      · have calcOne (o : Ω i) : a i o = L.p i o + (Real.exp t-1)*(if o∈hit i then L.p i o else 0) := by
          by_cases yes : o∈hit i <;> simp [a,pinned,here,yes];ring
        simp only [calcOne,sum_add_distrib,←mul_sum,L.total,ite_eq_right pinned,ite_eq_left here,one_mul]
        simp only [←sum_filter,filter_mem_eq_inter,univ_inter]
        linarith only [Real.add_one_le_exp ((Real.exp t-1)*(∑o∈hit i,L.p i o))]
      · simp [a,pinned,here,L.total]
  have prodBound := prod_le_prod₀ (s := univ) (fun i _ => sum_nonneg fun o _ => non i o) (fun i _ => each i)
  have factor : (∏i,((if i∈J then ∑o∈allow i,L.p i o else 1) *
      Real.exp (if i∈U then (Real.exp t-1)*(∑o∈hit i,L.p i o) else 0))) =
      cylinderMass L J allow * Real.exp ((Real.exp t-1)*(∑i∈U,∑o∈hit i,L.p i o)) := by
    rw [prod_mul_distrib,←Real.exp_sum,←sum_filter,←prod_filter]
    simp [cylinderMass,mul_sum]
  apply le_of_mul_le_mul_right (a := Real.exp (t*z)) _ (Real.exp_pos _)
  unfold prob
  exact (total.trans (prodBound.trans_eq factor)).trans_eq (by rw [mul_assoc,←Real.exp_add];congr 2;ring)

theorem small_counts (L : Law Ω) (J U : Finset E) (dis : Disjoint J U) (allow hit : ∀i,Finset (Ω i))
    {t z : ℝ} (negative : t≤0) (bad : (∀i,Ω i)→Prop) (low : ∀ x,bad x → ((U∩sampled hit x).card:ℝ) ≤ z) :
    prob L (fun x => cylinder J allow x ∧ bad x) ≤
    cylinderMass L J allow * Real.exp ((Real.exp t-1)*(∑ i∈U,∑ o∈hit i,L.p i o)-t*z) :=
  (prob_le_of_imp L _ _ (fun x h => ⟨h.1,mul_le_mul_of_nonpos_left (low x h.2) negative⟩)).trans
    (cylinder_count_tilt L J U dis allow hit t z)

end DesignThresholds.Process
