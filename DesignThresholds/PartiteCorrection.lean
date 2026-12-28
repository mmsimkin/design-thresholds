module

public import DesignThresholds.PartiteMarginals
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! A geometric correction on the allowed portion of a finite product. -/
noncomputable section
namespace DesignThresholds.Bulk.Partite
open Finset
open scoped Classical
variable {K V : Type*} [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V]

def restrictWeight (H : Tuple K V→Prop) (u : Tuple K V→ℝ) (x : Tuple K V) := if H x then u x else 0

def missingWeight (H : Tuple K V→Prop) (x : Tuple K V) : ℝ := if H x then 0 else 1

theorem restriction_loss (I : Finset K) (H : Tuple K V→Prop) (u : Tuple K V→ℝ) {B : ℝ}
    (cap : ∀x,|u x|≤B) (x) :
    |project I (restrictWeight H u) x-project I u x|≤B*project I (missingWeight H) x := by
  have den : 0<(Fintype.card (Tuple K V):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [←project_sub,project,project,abs_div,abs_of_pos den,←mul_div_assoc,div_le_div_iff_of_pos_right den]
  apply (abs_sum_le_sum_abs ..).trans
  rw [mul_sum]
  apply sum_le_sum
  intro y _
  by_cases yes : H (I.piecewise x y)
  · simp [restrictWeight,missingWeight,yes]
  · simpa [restrictWeight,missingWeight,yes] using cap (I.piecewise x y)

omit [Fintype K] [DecidableEq K] [Fintype V] [Nonempty V] in
theorem restrict_abs (H : Tuple K V→Prop) (u : Tuple K V→ℝ) {B : ℝ} (bn : 0≤B) (cap : ∀x,|u x|≤B) (x) :
    |restrictWeight H u x|≤B := by
  by_cases good : H x <;> simp [restrictWeight,good,cap,bn]

/-- One step of the repair. Zero prescribed faces have no allowed completions,
so truncation does not create error on them. -/
theorem correction_step (types : List (Finset K)) (row : Finset K→Tuple K V→ℝ) (H : Tuple K V→Prop)
    (f : Tuple K V→ℝ) {B δ loss : ℝ} (bn : 0≤B) (dn : 0≤δ)
    (fixed : ∀ I∈types, project I (row I)=row I)
    (agree : ∀ I∈types,∀ J∈types,∀ x,|project I (row J) x-project J (row I) x|≤δ)
    (small : ∀ I∈types,∀ x,|row I x-project I f x|≤B)
    (supported : ∀ x,¬H x → f x=0)
    (zeros : ∀ I∈types,∀ x,row I x=0 → ∀y,¬H (I.piecewise x y))
    (holes : ∀ I∈types,∀ x,row I x≠0 → project I (missingWeight H) x≤loss)
    (ln : 0≤loss) :
    let C := (3:ℝ)^types.length
    ∃ g : Tuple K V→ℝ, (∀x,¬H x → g x=0) ∧ (∀x,|g x-f x|≤C*B) ∧
      ∀ I∈types,∀x,|row I x-project I g x|≤C*δ+(C*B)*loss := by
  intro C
  let residual (I) (x : Tuple K V) := row I x-project I f x
  let u := liftRows residual types
  have localRow (I) (hi : I∈types) : project I (residual I)=residual I := by
    funext x
    change project I (fun t=>row I t-project I f t) x=row I x-project I f x
    rw [project_sub,congrFun (fixed I hi) x,project_project,inter_self]
  have compatible (I) (hi : I∈types) (J) (hj : J∈types) (x) :
      |project I (residual J) x-project J (residual I) x|≤δ := by
    change |project I (fun t=>row J t-project J f t) x-project J (fun t=>row I t-project I f t) x|≤δ
    rw [defect_compatibility];exact agree I hi J hj x
  obtain ⟨norm,err⟩ := liftRows_bound residual types bn dn small localRow compatible
  let g (x : Tuple K V) := f x+restrictWeight H u x
  have cn : 0≤C := by dsimp only [C];positivity
  have budget : 0≤C*B := mul_nonneg cn bn
  have supp (x) (no : ¬H x) : g x=0 := by simp [g,supported x no,restrictWeight,no]
  refine ⟨g,supp,fun x=>?_,?_⟩
  · simpa only [g,add_sub_cancel_left] using restrict_abs H u budget norm x
  · intro I hI x
    by_cases zero : row I x=0
    · have count : project I g x=0 := by
        simp only [project,supp _ (zeros I hI x zero _),sum_const_zero,zero_div]
      rw [zero,count,sub_zero,abs_zero]
      exact add_nonneg (mul_nonneg cn dn) (mul_nonneg budget ln)
    · have cost := (restriction_loss I H u norm x).trans
          (mul_le_mul_of_nonneg_left (holes I hI x zero) budget)
      have eq : row I x-project I g x =
          -(project I u x-residual I x) - (project I (restrictWeight H u) x-project I u x) := by
        change row I x-project I (fun t=>f t+restrictWeight H u t) x=_
        rw [project_add];dsimp only [residual];ring
      rw [eq]
      apply (abs_sub ..).trans
      rw [abs_neg]; exact add_le_add (err I hI x) cost


/-- A finite number of restricted corrections suffices for any positive error
floor above four times the lift's compatibility error. The total perturbation
from the initial weight is at most twice the initial lift budget. -/
theorem repair_weights (types : List (Finset K)) (row : Finset K→Tuple K V→ℝ) (H : Tuple K V→Prop)
    (f : Tuple K V→ℝ) {B δ loss goal : ℝ} (bn : 0≤B) (dn : 0≤δ) (ln : 0≤loss) (gp : 0<goal)
    (fixed : ∀ I∈types, project I (row I)=row I)
    (agree : ∀ I∈types,∀ J∈types,∀ x,|project I (row J) x-project J (row I) x|≤δ)
    (small : ∀ I∈types,∀ x,|row I x-project I f x|≤B)
    (supported : ∀ x,¬H x → f x=0)
    (zeros : ∀ I∈types,∀ x,row I x=0 → ∀y,¬H (I.piecewise x y))
    (holes : ∀ I∈types,∀ x,row I x≠0 → project I (missingWeight H) x≤loss)
    (floorRoom : 4*(3:ℝ)^types.length*δ≤goal) (lossRoom : (3:ℝ)^types.length*loss≤1/4) :
    ∃ g : Tuple K V→ℝ, (∀x,¬H x → g x=0) ∧ (∀x,|g x-f x|≤2*(3:ℝ)^types.length*B) ∧
      ∀ I∈types,∀x,|row I x-project I g x|≤goal := by
  let C := (3:ℝ)^types.length
  have cn : 0≤C := by dsimp only [C]; positivity
  change 4*C*δ≤goal at floorRoom
  change C*loss≤1/4 at lossRoom
  let err (j : ℕ) := B*(1/2:ℝ)^j
  have ep j : 0≤err j := mul_nonneg bn (by positivity)
  have next j : err (j+1)=err j/2 := by simp only [err,pow_succ];ring
  have steps (j : ℕ) : ∃ g : Tuple K V→ℝ, (∀x,¬H x → g x=0) ∧
      (∀x,|g x-f x|≤2*C*(B-err j)) ∧ ∀I∈types,∀x,|row I x-project I g x|≤max goal (err j) := by
    induction j with
    | zero =>
      refine ⟨f,supported,?_,?_⟩
      · intro x;simp [err]
      · intro I hi x
        exact (small I hi x).trans (by simpa only [err,pow_zero,mul_one] using le_max_right goal B)
    | succ j ih =>
      obtain ⟨g,supp,changeBound,rowBound⟩ := ih
      by_cases done : err j≤goal
      · refine ⟨g,supp,fun x => (changeBound x).trans ?_,fun I hi x => ?_⟩
        · rw [next]; apply mul_le_mul_of_nonneg_left _ (by positivity); linarith only [ep j]
        · exact (rowBound I hi x).trans ((max_eq_left done).le.trans (le_max_left ..))
      · have room := le_of_not_ge done
        obtain ⟨g',sh,pert,improved⟩ := correction_step types row H g (ep j) dn fixed agree
          (fun I hi x => by simpa only [max_eq_right room] using rowBound I hi x) supp zeros holes ln
        refine ⟨g',sh,?_,?_⟩
        · intro x
          have tri := abs_sub_le (g' x) (g x) (f x)
          have add := add_le_add (pert x) (changeBound x)
          change |g' x-g x|+|g x-f x|≤C*err j+2*C*(B-err j) at add
          rw [next]; exact (tri.trans add).trans_eq (by ring)
        · intro I hi x
          apply (improved I hi x).trans ((le_max_right goal (err (j+1))).trans' ?_)
          rw [next]
          have trunc := mul_le_mul_of_nonneg_right lossRoom (ep j)
          change C*δ+C*err j*loss≤_
          nlinarith only [floorRoom,room,trunc]
  obtain ⟨j,stop⟩ := exists_pow_lt_of_lt_one (div_pos gp (by linarith : 0<B+1)) (by norm_num : (1/2:ℝ)<1)
  have limit := (lt_div_iff₀ (by linarith : 0<B+1)).mp stop
  have reached : err j≤goal := by
    dsimp only [err];nlinarith only [limit,show 0≤(1/2:ℝ)^j by positivity]
  obtain ⟨g,supp,pert,rowBound⟩ := steps j
  refine ⟨g,supp,fun x => (pert x).trans ?_,fun I hi x => by simpa only [max_eq_left reached] using rowBound I hi x⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0≤2*C)
  linarith only [ep j]

end DesignThresholds.Bulk.Partite
