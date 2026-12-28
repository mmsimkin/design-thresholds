module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Piecewise
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! Uniform conditional averages on a finite product for the partite bulk weighting. -/
noncomputable section
namespace DesignThresholds.Bulk.Partite
open Finset
variable {K V : Type*} [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V]
abbrev Tuple (K V : Type*) := K→V

def project (I : Finset K) (f : Tuple K V→ℝ) (x : Tuple K V) : ℝ :=
  (∑ y : Tuple K V,f (I.piecewise x y))/Fintype.card (Tuple K V)

omit [Nonempty V] in
theorem project_congr (I : Finset K) {f g : Tuple K V→ℝ} (eq : ∀x,f x=g x) : project I f=project I g :=
  congrArg (project I) (funext eq)

omit [Nonempty V] in
theorem project_add (I : Finset K) (f g : Tuple K V→ℝ) (x) :
    project I (fun t => f t+g t) x=project I f x+project I g x := by
  simp only [project,sum_add_distrib,add_div]

omit [Nonempty V] in
theorem project_sub (I : Finset K) (f g : Tuple K V→ℝ) (x) :
    project I (fun t => f t-g t) x=project I f x-project I g x := by
  simp only [project,sum_sub_distrib,sub_div]

theorem project_const (I : Finset K) (a : ℝ) (x : Tuple K V) : project I (fun _=>a) x=a := by
  simp only [project,sum_const,card_univ,nsmul_eq_mul]
  field_simp

theorem project_abs (I : Finset K) (f : Tuple K V→ℝ) {B : ℝ} (cap : ∀x,|f x|≤B) (x : Tuple K V) :
    |project I f x|≤B := by
  have den : 0<(Fintype.card (Tuple K V):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [project,abs_div,abs_of_pos den,div_le_iff₀ den]
  apply (abs_sum_le_sum_abs ..).trans
  exact (sum_le_sum (fun t _ => cap (I.piecewise x t))).trans_eq (by simp [mul_comm])

omit [Fintype K] [Fintype V] [Nonempty V] in
private def exchange (I : Finset K) : (Tuple K V × Tuple K V) ≃ (Tuple K V × Tuple K V) where
  toFun yz := (I.piecewise yz.1 yz.2,I.piecewise yz.2 yz.1)
  invFun yz := (I.piecewise yz.1 yz.2,I.piecewise yz.2 yz.1)
  left_inv := by rintro ⟨y,z⟩; ext k <;> by_cases hi:k∈I <;> simp [piecewise,hi]
  right_inv := by rintro ⟨y,z⟩; ext k <;> by_cases hi:k∈I <;> simp [piecewise,hi]

omit [Nonempty V] in
private theorem sum_piecewise (I : Finset K) (g : Tuple K V→ℝ) :
    (∑ y : Tuple K V, ∑ z : Tuple K V, g (I.piecewise y z)) =
      Fintype.card (Tuple K V)*∑ z : Tuple K V,g z := by
  let f (t : Tuple K V × Tuple K V) := g t.1
  have eq := (exchange (V:=V) I).sum_comp f
  simp only [Fintype.sum_prod_type,exchange,f,Equiv.coe_fn_mk,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at eq
  exact eq

/-- Averaging while keeping I and then J fixed retains exactly I∩J. -/
theorem project_project (I J : Finset K) (f : Tuple K V→ℝ) (x) :
    project I (project J f) x=project (I∩J) f x := by
  have coord (y z : Tuple K V) : J.piecewise (I.piecewise x y) z=(I∩J).piecewise x (J.piecewise y z) := by
    funext k
    by_cases hI:k∈I <;> by_cases hJ:k∈J <;> simp [piecewise,hI,hJ]
  have sumEq := sum_piecewise J (fun v => f ((I∩J).piecewise x v))
  simp only [project,coord,div_eq_mul_inv,← sum_mul,sumEq]
  field_simp

theorem project_commute (I J : Finset K) (f : Tuple K V→ℝ) :
    project I (project J f)=project J (project I f) := by
  funext x;rw [project_project,project_project,inter_comm]

/-- Changing a fixed-coordinate function by its own marginal does nothing. -/
theorem project_local (I : Finset K) (f : Tuple K V→ℝ)
    (fixed : ∀x y,f (I.piecewise x y)=f x) (x) : project I f x=f x := by
  simpa only [project,fixed] using project_const I (f x) x

/-- Correct one type on the full product. Its new marginal agrees exactly
with its prescribed row when that row depends only on the type coordinates. -/
def enforce (row : Finset K→Tuple K V→ℝ) (I : Finset K) (u : Tuple K V→ℝ) :=
  fun x => u x + (row I x-project I u x)

def liftRows (row : Finset K→Tuple K V→ℝ) : List (Finset K)→Tuple K V→ℝ
  | [] => fun _ => 0
  | I :: rest => enforce row I (liftRows row rest)

theorem enforce_self (row : Finset K→Tuple K V→ℝ) (I : Finset K) (u : Tuple K V→ℝ)
    (fixed : project I (row I)=row I) : project I (enforce row I u)=row I := by
  funext x
  change project I (fun t=>u t+(row I t-project I u t)) x=_
  rw [project_add,project_sub,project_project,inter_self,congrFun fixed x]
  ring

/-- The error at a previous type grows by at most twice its earlier error
and the difference of the two projected target rows. -/
theorem enforce_other (row : Finset K→Tuple K V→ℝ) (I J : Finset K) (u : Tuple K V→ℝ)
    {b δ : ℝ} (prev : ∀x,|project I u x-row I x|≤b)
    (compatible : ∀x,|project I (row J) x-project J (row I) x|≤δ) (x) :
    |project I (enforce row J u) x-row I x|≤2*b+δ := by
  have diff := project_abs J (fun t=>project I u t-row I t) prev x
  rw [project_sub,←congrFun (project_commute I J u) x] at diff
  change |project I (fun t=>u t+(row J t-project J u t)) x-row I x|≤_
  rw [project_add,project_sub]
  have eq : project I u x+(project I (row J) x-project I (project J u) x)-row I x =
      (project I u x-row I x)+(project I (row J) x-project J (row I) x)-
        (project I (project J u) x-project J (row I) x) := by ring
  rw [eq]
  linarith only [abs_sub ((project I u x-row I x)+(project I (row J) x-project J (row I) x)) (project I (project J u) x-project J (row I) x),abs_add_le (project I u x-row I x) (project I (row J) x-project J (row I) x),
    prev x,compatible x,diff]

/-- A bounded lift of an approximately compatible system. Both constants
depend solely on the number of types and the theorem allows zero error. -/
theorem liftRows_bound (row : Finset K→Tuple K V→ℝ) (types : List (Finset K)) {B δ : ℝ}
    (bn : 0≤B) (en : 0≤δ) (norm : ∀ I∈types,∀ x,|row I x|≤B)
    (fixed : ∀ I∈types, project I (row I)=row I)
    (agree : ∀ I∈types,∀ J∈types,∀x,|project I (row J) x-project J (row I) x|≤δ) :
    (∀ x,|liftRows row types x|≤(3:ℝ)^types.length*B) ∧
      ∀ I∈types,∀x,|project I (liftRows row types) x-row I x|≤(3:ℝ)^types.length*δ := by
  induction types with
  | nil => simp [liftRows,bn]
  | cons J rest ih =>
    have jr : J∈J::rest := List.mem_cons_self
    obtain ⟨old,rows⟩ := ih (fun I hi => norm I (List.mem_cons_of_mem _ hi))
      (fun I hi => fixed I (List.mem_cons_of_mem _ hi))
      (fun I hi T ht => agree I (List.mem_cons_of_mem _ hi) T (List.mem_cons_of_mem _ ht))
    have Kone : (1:ℝ)≤3^rest.length := one_le_pow₀ (by norm_num)
    simp only [List.length_cons,pow_succ,liftRows]
    constructor
    · intro x
      let u := liftRows row rest
      have n := norm J jr x
      have av := project_abs J u old x
      change |u x+(row J x-project J u x)|≤_
      linarith only [old x,av,n,abs_add_le (u x) (row J x-project J u x),abs_sub (row J x) (project J u x),
        mul_le_mul_of_nonneg_right Kone bn]
    · intro I hi x
      rcases List.mem_cons.mp hi with rfl|mem
      · rw [congrFun (enforce_self row I _ (fixed I jr)) x,sub_self,abs_zero]
        positivity
      · have oldRow := enforce_other row I J _ (rows I mem) (agree I hi J jr) x
        linarith only [oldRow,mul_le_mul_of_nonneg_right Kone en]

/-- Subtracting the marginals of one global weight leaves the compatibility
error unchanged, which allows iterating on successive defects. -/
theorem defect_compatibility (row : Finset K→Tuple K V→ℝ) (f : Tuple K V→ℝ) (I J : Finset K) (x) :
    project I (fun t=>row J t-project J f t) x-project J (fun t=>row I t-project I f t) x =
      project I (row J) x-project J (row I) x := by
  rw [project_sub,project_sub,congrFun (project_commute I J f) x];ring

end DesignThresholds.Bulk.Partite
