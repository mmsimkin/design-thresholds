module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Finite independent categorical outcomes at physical blocks in §2. -/
noncomputable section
open Classical
namespace DesignThresholds.Bulk.Product
variable {E : Type*} [Fintype E] [DecidableEq E] {Ω : E → Type*} [∀ i, Fintype (Ω i)]

/-- All main and auxiliary outcomes of a block can be encoded together.
Only distinct physical blocks are required to be independent. -/
structure Law (Ω : E → Type*) [∀ i, Fintype (Ω i)] where
  p : ∀ i, Ω i → ℝ
  nonneg : ∀ i o, 0 ≤ p i o
  total : ∀ i, ∑ o, p i o = 1

variable (L : Law Ω)

def prob (A : (∀ i, Ω i) → Prop) : ℝ :=
  ∑ x : ∀ i, Ω i, if A x then ∏ i, L.p i (x i) else 0

def mean (X : ∀ i, Ω i → ℝ) (i : E) : ℝ := ∑ o, L.p i o*X i o

def cylinder (J : Finset E) (allowed : ∀ i, Finset (Ω i)) (x : ∀ i, Ω i) : Prop :=
  ∀ i ∈ J, x i ∈ allowed i

def cylinderMass (J : Finset E) (allowed : ∀ i, Finset (Ω i)) : ℝ :=
  ∏ i ∈ J, ∑ o ∈ allowed i, L.p i o

theorem prob_cylinder (J : Finset E) (allowed : ∀ i, Finset (Ω i)) :
    prob L (cylinder J allowed) = cylinderMass L J allowed := by
  classical
  let a (i : E) (o : Ω i) := if i ∈ J ∧ o ∉ allowed i then 0 else L.p i o
  have product (x : ∀ i, Ω i) : (if cylinder J allowed x then ∏ i, L.p i (x i) else 0) =
      ∏ i, a i (x i) := by
    by_cases h : cylinder J allowed x
    · rw [ite_eq_left h]; apply Finset.prod_congr rfl; intro i _
      exact (ite_eq_right (fun bad : i ∈ J ∧ x i ∉ allowed i => bad.2 (h i bad.1))).symm
    · rw [ite_eq_right h]; unfold cylinder at h; push Not at h
      obtain ⟨i,hi,bad⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [a,hi,bad])).symm
  unfold prob
  simp_rw [product]
  rw [← Fintype.prod_sum]
  have each (i : E) : (∑ o, a i o) = if i ∈ J then ∑ o ∈ allowed i, L.p i o else 1 := by
    by_cases hi : i ∈ J
    · simp [a,hi]
    · simp [a,hi,L.total]
  simp only [each,Finset.prod_ite,Finset.prod_const_one,mul_one,Finset.filter_mem_eq_inter,
    Finset.univ_inter,cylinderMass]

omit [Fintype E] [DecidableEq E] in
/-- Exponential moment of a single nonnegative categorical summand, using
its first moment and the deterministic bound d. Both signs of t are allowed. -/
theorem one_mgf (X : ∀ i, Ω i → ℝ) (i : E) {t d : ℝ} (range : ∀ o, 0 ≤ X i o ∧ X i o ≤ d)
    (small : |t| * d ≤ 1) :
    ∑ o, L.p i o*Real.exp (t*X i o) ≤ Real.exp ((t+t^2*d)*mean L X i) := by
  have point (o) : Real.exp (t*X i o) ≤ 1+(t+t^2*d)*X i o := by
    have h := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (x := t*X i o) (by
      rw [abs_mul,abs_of_nonneg (range o).1]
      exact (mul_le_mul_of_nonneg_left (range o).2 (abs_nonneg _)).trans small))
    nlinarith only [h,mul_le_mul_of_nonneg_right (range o).2
      (mul_nonneg (sq_nonneg t) (range o).1)]
  apply (Finset.sum_le_sum (fun o _ => mul_le_mul_of_nonneg_left (point o) (L.nonneg i o))).trans
  have eq : (∑ o, L.p i o*(1+(t+t^2*d)*X i o)) = 1+(t+t^2*d)*mean L X i := by
    simp only [mul_add,mul_one,Finset.sum_add_distrib,L.total,mean,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro o _; ring
  rw [eq]
  linarith only [Real.add_one_le_exp ((t+t^2*d)*mean L X i)]

/-- Exact cylinder probability factors out of the exponential tail of the
unrevealed coordinates. The cylinder may specify full outcomes or merely
presence; probability-zero prescriptions are included. -/
theorem cylinder_tail (J : Finset E) (allowed : ∀ i, Finset (Ω i))
    (X : ∀ i, Ω i → ℝ) {d t gap : ℝ} (range : ∀ i ∉ J, ∀ o, 0 ≤ X i o ∧ X i o ≤ d)
    (small : |t| * d ≤ 1) (bad : (∀ i, Ω i) → Prop)
    (deviates : ∀ x, cylinder J allowed x → bad x →
      gap ≤ t*(∑ i ∈ Finset.univ \ J, (X i (x i) - mean L X i))) :
    prob L (fun x => cylinder J allowed x ∧ bad x) ≤ cylinderMass L J allowed *
      Real.exp (t^2*d*(∑ i ∈ Finset.univ \ J, mean L X i)-gap) := by
  classical
  let μ := ∑ i ∈ Finset.univ \ J, mean L X i
  let a (i : E) (o : Ω i) := if i ∈ J then (if o ∈ allowed i then L.p i o else 0)
    else L.p i o * Real.exp (t*X i o)
  have non (i) (o : Ω i) : 0 ≤ a i o := by
    dsimp only [a]; split_ifs <;> first | exact L.nonneg .. | positivity | exact mul_nonneg (L.nonneg ..) (Real.exp_pos _).le
  have dominates (x : ∀ i, Ω i) :
      (@ite ℝ (cylinder J allowed x ∧ bad x) (Classical.propDecidable _) (∏ i, L.p i (x i)) 0)*Real.exp (gap+t*μ) ≤
      ∏ i, a i (x i) := by
    by_cases h : cylinder J allowed x ∧ bad x
    · rw [ite_eq_left h]
      have gap' := deviates x h.1 h.2
      rw [Finset.sum_sub_distrib] at gap'
      have e : gap+t*μ ≤ ∑ i ∈ Finset.univ \ J, t*X i (x i) := by
        rw [← Finset.mul_sum]
        change gap ≤ t*(_-μ) at gap'
        linarith
      apply (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr e)
        (Finset.prod_nonneg fun i _ => L.nonneg i _)).trans_eq
      rw [Real.exp_sum,← Finset.prod_sdiff (Finset.subset_univ J),mul_assoc]
      rw [← Finset.prod_sdiff (s₁ := J) (s₂ := Finset.univ) (f := fun i => a i (x i)) (Finset.subset_univ J)]
      have ej : (∏ i ∈ J, a i (x i)) = ∏ i ∈ J, L.p i (x i) :=
        Finset.prod_congr rfl fun i hi => by simp [a,hi,h.1 i hi]
      have er : (∏ i ∈ Finset.univ \ J, a i (x i)) =
          (∏ i ∈ Finset.univ \ J, L.p i (x i)) *
            ∏ i ∈ Finset.univ \ J, Real.exp (t*X i (x i)) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i hi => by simp [a,(Finset.mem_sdiff.mp hi).2]
      rw [ej,er]; ring
    · rw [ite_eq_right h,zero_mul]
      exact Finset.prod_nonneg (fun i _ => non i _)
  have mark := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => dominates x)
  rw [← Finset.sum_mul,← Fintype.prod_sum] at mark
  have expbound : (∏ i, ∑ o, a i o) ≤ cylinderMass L J allowed * Real.exp ((t+t^2*d)*μ) := by
    rw [← Finset.prod_sdiff (Finset.subset_univ J),mul_comm]
    apply mul_le_mul
    · apply le_of_eq
      apply Finset.prod_congr rfl
      intro i hi
      simp [a,hi]
    · rw [show (t+t^2*d)*μ = ∑ i ∈ Finset.univ \ J, (t+t^2*d)*mean L X i from Finset.mul_sum ..,Real.exp_sum]
      apply Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg (fun o _ => non i o))
      intro i hi
      simp only [a,ite_eq_right (Finset.mem_sdiff.mp hi).2]
      exact one_mgf L X i (range i (Finset.mem_sdiff.mp hi).2) small
    · exact Finset.prod_nonneg fun i _ => Finset.sum_nonneg (fun o _ => non i o)
    · exact Finset.prod_nonneg fun i _ => Finset.sum_nonneg (fun o _ => L.nonneg i o)
  have bound := mark.trans expbound
  apply le_of_mul_le_mul_right (a := Real.exp (gap+t*μ)) _ (Real.exp_pos _)
  unfold prob
  apply bound.trans_eq
  rw [mul_assoc,← Real.exp_add]
  congr 2; dsimp [μ]; ring

/-- Finite union bound, allowing an inclusion rather than equality of bad events. -/
theorem prob_cover {I : Type*} (tests : Finset I) (event : (∀ i, Ω i) → Prop)
    (bad : I → (∀ i, Ω i) → Prop) (cover : ∀ x, event x → ∃ t ∈ tests, bad t x) :
    prob L event ≤ ∑ t ∈ tests, prob L (bad t) := by
  classical
  unfold prob
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro x _
  have non : 0 ≤ ∏ i, L.p i (x i) := Finset.prod_nonneg (fun i _ => L.nonneg i _)
  have item (t : I) : 0 ≤ (if bad t x then ∏ i, L.p i (x i) else 0) := by split_ifs <;> first | exact non | exact le_rfl
  by_cases h : event x
  · obtain ⟨t,ht,hh⟩ := cover x h
    rw [ite_eq_left h]
    have one := Finset.single_le_sum (fun t (_ : t ∈ tests) => item t) ht
    simpa only [ite_eq_left hh] using one
  · rw [ite_eq_right h]; exact Finset.sum_nonneg (fun t _ => item t)

end DesignThresholds.Bulk.Product
