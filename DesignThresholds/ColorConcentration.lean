module

public import DesignThresholds.BulkProduct
public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-! Bounded differences for the independent categorical outcomes at physical
faces in §6. Arbitrary changes of a colour count as one coordinate change. -/
noncomputable section
namespace DesignThresholds.Bulk.Product
open Finset
variable {E : Type*} [Fintype E] [DecidableEq E] {Ω : E→Type*} [∀ i,Fintype (Ω i)]
variable (L : Law Ω)

def expectation (X : (∀ i,Ω i)→ℝ) : ℝ := ∑ x : ∀ i,Ω i, (∏ i, L.p i (x i))*X x

def averageAt (i : E) (X : (∀ i,Ω i)→ℝ) (x : ∀ i,Ω i) : ℝ :=
  ∑ o, L.p i o * X (Function.update x i o)

private def swapEntry (i : E) : ((∀ j,Ω j) × Ω i) ≃ ((∀ j,Ω j) × Ω i) where
  toFun z := (Function.update z.1 i z.2,z.1 i)
  invFun z := (Function.update z.1 i z.2,z.1 i)
  left_inv z := by rcases z with ⟨x,o⟩; simp [Function.update_idem]
  right_inv z := by rcases z with ⟨x,o⟩; simp [Function.update_idem]

private theorem balance (i : E) (x : ∀ i,Ω i) (o : Ω i) :
    (∏ j, L.p j (x j))*L.p i o = (∏ j, L.p j (Function.update x i o j))*L.p i (x i) := by
  rw [←mul_prod_erase _ (fun j => L.p j (x j)) (mem_univ i),
    ←mul_prod_erase _ (fun j => L.p j (Function.update x i o j)) (mem_univ i)]
  simp only [Function.update_self]
  have other := prod_congr (s₁:=univ.erase i) (s₂:=univ.erase i) rfl
    (fun j hj => congrArg (L.p j) (Function.update_of_ne (mem_erase.mp hj).1 o x))
  rw [other]
  ring

theorem expectation_average (i : E) (X : (∀ i,Ω i)→ℝ) :
    expectation L (averageAt L i X) = expectation L X := by
  classical
  let a (z : (∀ j,Ω j) × Ω i) := (∏ j, L.p j (z.1 j))*L.p i z.2*X (Function.update z.1 i z.2)
  let b (z : (∀ j,Ω j) × Ω i) := (∏ j, L.p j (z.1 j))*L.p i z.2*X z.1
  have eq : ∑ z,a z = ∑ z,b z := Fintype.sum_equiv (swapEntry i) a b (by
    rintro ⟨x,o⟩
    exact congrArg (· * X (Function.update x i o)) (balance L i x o))
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at eq
  unfold expectation averageAt
  simp only [mul_sum,←mul_assoc]
  apply eq.trans
  apply sum_congr rfl
  intro x _
  dsimp [b]
  rw [← sum_mul,←mul_sum,L.total,mul_one]

omit [Fintype E] [DecidableEq E] in
private theorem average_range (i : E) (Y : Ω i → ℝ) {c : ℝ} (osc : ∀ a b, |Y a-Y b|≤c) (o : Ω i) :
    |Y o - ∑ b,L.p i b*Y b| ≤ c := by
  have ident : Y o - ∑ b,L.p i b*Y b = ∑ b,L.p i b*(Y o-Y b) := by
    simp only [mul_sub,sum_sub_distrib,←sum_mul,L.total,one_mul]
  rw [ident]
  calc
    _ ≤ ∑ b, |L.p i b*(Y o-Y b)| := abs_sum_le_sum_abs ..
    _ ≤ ∑ b, L.p i b*c := sum_le_sum (fun b _ => by
      rw [abs_mul,abs_of_nonneg (L.nonneg i b)]
      exact mul_le_mul_of_nonneg_left (osc o b) (L.nonneg i b))
    _ = c := by rw [←sum_mul,L.total,one_mul]

omit [Fintype E] [DecidableEq E] in
private theorem average_exp (i : E) (Y : Ω i→ℝ) {t c : ℝ} (osc : ∀ o p, |Y o-Y p|≤c)
    (small : |t| *c≤1) : (∑ o,L.p i o*Real.exp (t*Y o)) ≤
      Real.exp ((t*c)^2)*Real.exp (t*∑ o,L.p i o*Y o) := by
  let m := ∑ o,L.p i o*Y o
  let d := fun o => t*(Y o-m)
  have point (o) : Real.exp (d o) ≤ 1+d o+(t*c)^2 := by
    have use : |d o|≤|t| *c := by
      rw [show d o=t*(Y o-m) from rfl,abs_mul]
      exact mul_le_mul_of_nonneg_left (average_range L i Y osc o) (abs_nonneg _)
    have sq := pow_le_pow_left₀ (abs_nonneg _) use 2
    simp only [mul_pow,sq_abs] at sq
    have rem := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (use.trans small))
    nlinarith only [sq,rem]
  have cancels : ∑ o,L.p i o*d o = 0 := by
    simp only [d,mul_left_comm (L.p i _ ) t,←mul_sum,mul_sub,sum_sub_distrib,←sum_mul,L.total,one_mul,m]
    ring
  have centered : (∑ o,L.p i o*Real.exp (d o)) ≤ Real.exp ((t*c)^2) := by
    apply (sum_le_sum (fun o _ => mul_le_mul_of_nonneg_left (point o) (L.nonneg i o))).trans
    simp only [mul_add,mul_one,sum_add_distrib,cancels,L.total,←sum_mul,add_zero,one_mul]
    linarith only [Real.add_one_le_exp ((t*c)^2)]
  calc
    _ = ∑ o,(L.p i o*Real.exp (d o))*Real.exp (t*m) := by
      apply sum_congr rfl
      intro o _
      rw [mul_assoc,←Real.exp_add]
      congr 2
      dsimp [d]
      ring
    _ ≤ _ := by rw [←sum_mul]; exact mul_le_mul_of_nonneg_right centered (Real.exp_pos _).le


theorem expectation_const (z : ℝ) : expectation L (fun _ => z) = z := by
  simp only [expectation,←sum_mul,←Fintype.prod_sum,L.total,prod_const_one,one_mul]

theorem expectation_mono {X Y : (∀ i,Ω i) → ℝ} (le : ∀ x,X x≤Y x) :
    expectation L X ≤ expectation L Y :=
  sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (le x) (prod_nonneg (fun i _ => L.nonneg i (x i))))

theorem expectation_scale (k : ℝ) (X : (∀ i,Ω i)→ℝ) :
    expectation L (fun x => k*X x)=k*expectation L X := by
  simp only [expectation,mul_sum]
  exact sum_congr rfl (fun _ _ => mul_left_comm ..)

private theorem expectation_support_mgf (J : Finset E) {t : ℝ} (c : E→ℝ) (X : (∀ i,Ω i)→ℝ)
    (dep : ∀ x y : ∀ i,Ω i, (∀ i∈J,x i=y i) → X x=X y)
    (osc : ∀ i∈J, ∀ x o, |X (Function.update x i o)-X x|≤c i)
    (small : ∀ i∈J, |t| *c i≤1) :
    expectation L (fun x => Real.exp (t*X x)) ≤ Real.exp (t*expectation L X+∑ i∈J,(t*c i)^2) := by
  classical
  induction J using Finset.induction_on generalizing X with
  | empty =>
    have inhabit (i) : Nonempty (Ω i) := by
      by_contra! nope
      haveI : IsEmpty (Ω i) := nope
      simpa using L.total i
    let a := fun i => Classical.choice (inhabit i)
    have fixed : X=(fun _ => X a) := funext (fun x => dep x a (by simp))
    rw [fixed,expectation_const,expectation_const,sum_empty,add_zero]
  | @insert i J outside ih =>
    let Y := averageAt L i X
    have depY (x y) (agree : ∀ j∈J,x j=y j) : Y x=Y y := by
      apply sum_congr rfl
      intro o _
      apply congrArg (L.p i o * ·)
      apply dep
      intro j hj
      rcases mem_insert.mp hj with eq|mem
      · subst j; simp
      · have ne : j≠i := fun e => outside (e ▸ mem)
        simpa only [Function.update_of_ne ne] using agree j mem
    have oscY (j) (mem : j∈J) (x) (o : Ω j) : |Y (Function.update x j o)-Y x|≤c j := by
      unfold Y averageAt
      rw [←sum_sub_distrib]
      apply (abs_sum_le_sum_abs ..).trans
      have ne : j≠i := fun eq => outside (eq ▸ mem)
      calc
        _ ≤ ∑ b, L.p i b*c j := sum_le_sum (fun b _ => by
          rw [←mul_sub,abs_mul,abs_of_nonneg (L.nonneg i b),Function.update_comm ne]
          exact mul_le_mul_of_nonneg_left (osc j (mem_insert_of_mem mem) _ o) (L.nonneg _ _))
        _ = _ := by rw [←sum_mul,L.total,one_mul]
    have inductiveBound := ih Y depY oscY (fun j hj => small j (mem_insert_of_mem hj))
    have step (x : ∀ i,Ω i) : averageAt L i (fun a => Real.exp (t*X a)) x ≤ Real.exp ((t*c i)^2)*Real.exp (t*Y x) := by
      apply average_exp L i (fun o => X (Function.update x i o)) _ (small i (mem_insert_self ..))
      intro o b
      simpa only [Function.update_idem] using osc i (mem_insert_self ..) (Function.update x i b) o
    rw [←expectation_average L i (fun x => Real.exp (t*X x))]
    apply (expectation_mono L step).trans
    rw [expectation_scale]
    apply (mul_le_mul_of_nonneg_left inductiveBound (Real.exp_pos _).le).trans_eq
    rw [←Real.exp_add,show expectation L Y=expectation L X from expectation_average ..,sum_insert outside]
    congr 1
    ring

/-- A function of independently coloured physical faces has bounded
differences with a separate oscillation for every face. -/
theorem categorical_mgf {t : ℝ} (c : E→ℝ) (X : (∀ i,Ω i)→ℝ)
    (osc : ∀ i x o, |X (Function.update x i o)-X x|≤c i) (small : ∀ i, |t| *c i≤1) :
    expectation L (fun x => Real.exp (t*X x)) ≤ Real.exp (t*expectation L X+∑ i,(t*c i)^2) :=
  expectation_support_mgf L univ c X (fun _ _ h => congrArg X (funext (fun i => h i (mem_univ i))))
    (fun i _ => osc i) (fun i _ => small i)


theorem prob_indicator (A : (∀ i,Ω i)→Prop) [DecidablePred A] :
    prob L A = expectation L (fun x => if A x then 1 else 0) := by
  classical
  apply sum_congr rfl
  intro x _
  by_cases h : A x <;> simp [h]

/-- An exponential tail at a freely chosen nonnegative tilt, for either
direction of the deviation from the exact mean. -/
theorem categorical_tail {t : ℝ} (ht : 0≤t) (c : E→ℝ) (X : (∀ i,Ω i)→ℝ) (z : ℝ)
    (osc : ∀ i x o, |X (Function.update x i o)-X x|≤c i) (small : ∀ i, t*c i≤1) :
    prob L (fun x => z≤|X x-expectation L X|) ≤ 2*Real.exp ((∑ i,(t*c i)^2)-t*z) := by
  classical
  let m := expectation L X
  let bad := fun x => z≤|X x-m|
  have centered (u : ℝ) (ok : ∀ i, |u| *c i≤1) :
      expectation L (fun x => Real.exp (u*(X x-m))) ≤ Real.exp (∑ i,(u*c i)^2) := by
    have eq (x) : Real.exp (u*(X x-m))=Real.exp (-(u*m))*Real.exp (u*X x) := by rw [←Real.exp_add]; congr 1; ring
    simp_rw [eq]
    rw [expectation_scale]
    apply (mul_le_mul_of_nonneg_left (categorical_mgf L c X osc ok) (Real.exp_pos _).le).trans_eq
    rw [←Real.exp_add]
    congr 1
    dsimp [m]
    ring
  have pos := centered t (by simpa only [abs_of_nonneg ht] using small)
  have neg := centered (-t) (by simpa only [abs_neg,abs_of_nonneg ht] using small)
  simp only [neg_mul,even_two.neg_pow] at neg
  have point (x) : Real.exp (t*z)*(if bad x then 1 else 0) ≤
      Real.exp (t*(X x-m))+Real.exp ((-t)*(X x-m)) := by
    split_ifs with hx
    · rw [mul_one]
      rcases le_or_gt 0 (X x-m) with hp|hn
      · change z≤|X x-m| at hx
        rw [abs_of_nonneg hp] at hx
        exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx ht)).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
      · change z≤|X x-m| at hx
        rw [abs_of_neg hn] at hx
        apply (le_add_of_nonneg_left (Real.exp_pos _).le : _≤Real.exp _+_).trans' (Real.exp_le_exp.mpr ?_)
        linarith only [mul_le_mul_of_nonneg_left hx ht]
    · rw [mul_zero]
      exact add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  have both := expectation_mono L point
  rw [expectation_scale,←prob_indicator] at both
  have split : expectation L (fun x => Real.exp (t*(X x-m))+Real.exp ((-t)*(X x-m))) =
      expectation L (fun x => Real.exp (t*(X x-m)))+expectation L (fun x => Real.exp ((-t)*(X x-m))) := by
    simp only [expectation,mul_add,sum_add_distrib]
  rw [split] at both
  have bound := both.trans (add_le_add pos (by simpa only [neg_mul] using neg))
  have div := (le_div_iff₀ (Real.exp_pos (t*z))).mpr (show prob L bad * Real.exp (t*z) ≤ 2*Real.exp _ by
    rw [mul_comm,two_mul]; exact bound)
  simpa only [Real.exp_sub,mul_div_assoc] using div

end DesignThresholds.Bulk.Product
