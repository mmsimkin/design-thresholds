module

public import DesignThresholds.VariableBernoulli
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! Exponential tails under independent thinning with coordinate-specific retention rates. -/
noncomputable section
namespace DesignThresholds.VariableBernoulli
variable {E : Type*} [DecidableEq E]

def prob (Q : Finset E) (w : E → ℝ) (event : Finset E → Prop) : ℝ := by
  classical
  exact expect Q w (fun H => if event H then 1 else 0)

theorem expect_const (Q : Finset E) (w : E → ℝ) (a : ℝ) : expect Q w (fun _ => a) = a := by
  simp [expect, ← Finset.sum_mul, sum_weight]

theorem expect_add (Q : Finset E) (w : E → ℝ) (X Y : Finset E → ℝ) :
    expect Q w (fun H => X H + Y H) = expect Q w X + expect Q w Y := by
  simp [expect, mul_add, Finset.sum_add_distrib]

theorem expect_mono (Q : Finset E) {w : E → ℝ} (lo : ∀ e ∈ Q, 0 ≤ w e) (hi : ∀ e ∈ Q, w e ≤ 1)
    {X Y : Finset E → ℝ} (h : ∀ H ⊆ Q, X H ≤ Y H) : expect Q w X ≤ expect Q w Y :=
  Finset.sum_le_sum (fun H hh => mul_le_mul_of_nonneg_left (h H (Finset.mem_powerset.mp hh))
    (weight_nonneg (Finset.mem_powerset.mp hh) lo hi))

theorem expect_const_mul (Q : Finset E) (w : E → ℝ) (a : ℝ) (X : Finset E → ℝ) :
    expect Q w (fun H => a * X H) = a * expect Q w X := by
  simp [expect, Finset.mul_sum, mul_left_comm]

theorem event_bound (Q : Finset E) {w : E → ℝ} (lo : ∀ e ∈ Q, 0 ≤ w e) (hi : ∀ e ∈ Q, w e ≤ 1)
    (event : Finset E → Prop) (X : Finset E → ℝ) (a : ℝ) (hn : ∀ H ⊆ Q, 0 ≤ X H)
    (he : ∀ H ⊆ Q, event H → a ≤ X H) : a * prob Q w event ≤ expect Q w X := by
  classical
  rw [prob, ← expect_const_mul]
  refine expect_mono Q lo hi (fun H hH => ?_)
  by_cases h : event H
  · simpa [h] using he H hH h
  · simpa [h] using hn H hH

theorem expect_insert {Q : Finset E} {e : E} (he : e ∉ Q) (w : E → ℝ) (X : Finset E → ℝ) :
    expect (insert e Q) w X =
      (1-w e) * expect Q w X + w e * expect Q w (fun H => X (insert e H)) := by
  unfold expect
  rw [Finset.sum_powerset_insert he, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun H hH => ?_
    have hn : e ∉ H := fun h => he (Finset.mem_powerset.mp hH h)
    rw [weight, weight, Finset.insert_sdiff_of_notMem _ hn,
      Finset.prod_insert (fun h => he (Finset.mem_sdiff.mp h).1)]
    ring
  · refine Finset.sum_congr rfl fun H hH => ?_
    have hn : e ∉ H := fun h => he (Finset.mem_powerset.mp hH h)
    rw [weight, weight, Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem he,
      Finset.prod_insert hn]
    ring

/-- The two outcomes of one fresh bit, centered at their Bernoulli average. -/
private theorem mix_exp {p x y t c : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (osc : |y-x| ≤ c) (small : |t| *c ≤ 1) :
    (1-p)*Real.exp (t*x) + p*Real.exp (t*y) ≤
      Real.exp ((t*c)^2) * Real.exp (t*((1-p)*x+p*y)) := by
  let z := t*(y-x)
  let g := t*((1-p)*x+p*y)
  have ht : |z| ≤ |t| *c := by dsimp [z]; rw [abs_mul]; exact mul_le_mul_of_nonneg_left osc (abs_nonneg _)
  have lower (f : ℝ) (hf : |f| ≤ 1) : Real.exp (f*z) ≤ 1 + f*z + (t*c)^2 := by
    have h : |f*z| ≤ |t| *c := by rw [abs_mul]; exact (mul_le_mul hf ht (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have rem := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (h.trans small))
    have bound := pow_le_pow_left₀ (abs_nonneg _) h 2
    simp only [mul_pow, sq_abs] at bound
    linarith only [rem,bound]
  have lo := lower (-p) (by rwa [abs_neg, abs_of_nonneg hp])
  have hi := lower (1-p) (by rw [abs_of_nonneg (sub_nonneg.mpr hp')]; linarith)
  have m : (1-p)*Real.exp (-p*z) + p*Real.exp ((1-p)*z) ≤ Real.exp ((t*c)^2) := by
    linarith only [mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr hp'), mul_le_mul_of_nonneg_left hi hp,
      Real.add_one_le_exp ((t*c)^2)]
  have e₀ : t*x = -p*z + g := by dsimp [z,g]; ring
  have e₁ : t*y = (1-p)*z + g := by dsimp [z,g]; ring
  change _ ≤ Real.exp _ * Real.exp g
  rw [e₀, e₁, Real.exp_add, Real.exp_add]
  linarith only [mul_le_mul_of_nonneg_right m (Real.exp_pos g).le]

/-- Bound the moment generating function after averaging successive fresh bits. The
coordinate envelope is deterministic and need only hold for subhosts of `Q`. -/
theorem bounded_differences_mgf (Q : Finset E) {t : ℝ} {w : E → ℝ} (lo : ∀ e ∈ Q, 0 ≤ w e) (hi : ∀ e ∈ Q, w e ≤ 1)
    (X : Finset E → ℝ) (c : E → ℝ)
    (osc : ∀ e ∈ Q, ∀ H ⊆ Q, |X (insert e H)-X H| ≤ c e) (small : ∀ e ∈ Q, |t| *c e ≤ 1) :
    expect Q w (fun H => Real.exp (t*X H)) ≤ Real.exp (t*expect Q w X + ∑ e ∈ Q, (t*c e)^2) := by
  classical
  induction Q using Finset.induction_on generalizing X with
  | empty => simp [expect, weight]
  | @insert e Q he ih =>
    have hp := lo e (Finset.mem_insert_self ..)
    have hp' := hi e (Finset.mem_insert_self ..)
    have hlow (f) (hf : f ∈ Q) := lo f (Finset.mem_insert_of_mem hf)
    have hhigh (f) (hf : f ∈ Q) := hi f (Finset.mem_insert_of_mem hf)
    let Y := fun H => (1-w e)*X H + w e*X (insert e H)
    have hY (f) (hf : f ∈ Q) (H : Finset E) (hH : H ⊆ Q) : |Y (insert f H)-Y H| ≤ c f := by
      have h₀ := abs_le.mp (osc f (Finset.mem_insert_of_mem hf) H (hH.trans (Finset.subset_insert ..)))
      have h₁ := abs_le.mp (osc f (Finset.mem_insert_of_mem hf) (insert e H) (Finset.insert_subset_insert _ hH))
      dsimp [Y]
      rw [Finset.insert_comm e f]
      apply abs_le.mpr
      constructor
      · linarith only [mul_le_mul_of_nonneg_left h₀.1 (sub_nonneg.mpr hp'), mul_le_mul_of_nonneg_left h₁.1 hp]
      · linarith only [mul_le_mul_of_nonneg_left h₀.2 (sub_nonneg.mpr hp'), mul_le_mul_of_nonneg_left h₁.2 hp]
    have recur :=  ih hlow hhigh Y hY (fun f hf => small f (Finset.mem_insert_of_mem hf))
    have hm : expect (insert e Q) w X = expect Q w Y := by
      rw [expect_insert he]
      dsimp only [Y]; rw [expect_add,expect_const_mul,expect_const_mul]
    have split : expect (insert e Q) w (fun H => Real.exp (t*X H)) =
        expect Q w (fun H => (1-w e)*Real.exp (t*X H)+w e*Real.exp (t*X (insert e H))) := by
      rw [expect_insert he, expect_add, expect_const_mul, expect_const_mul]
    rw [split, hm, Finset.sum_insert he]
    calc
      _ ≤ expect Q w (fun H => Real.exp ((t*c e)^2)*Real.exp (t*Y H)) :=
        expect_mono Q hlow hhigh (fun H hH => mix_exp hp hp' (osc e (Finset.mem_insert_self ..) H
          (hH.trans (Finset.subset_insert ..))) (small e (Finset.mem_insert_self ..)))
      _ ≤ Real.exp ((t*c e)^2)*Real.exp (t*expect Q w Y + ∑ f ∈ Q, (t*c f)^2) := by
        rw [expect_const_mul]; exact mul_le_mul_of_nonneg_left recur (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- Two-sided bounded-differences tail with a free tilt `t ≥ 0`. -/
theorem bounded_differences_tail (Q : Finset E) {t : ℝ} {w : E → ℝ} (lo : ∀ e ∈ Q, 0 ≤ w e) (hi : ∀ e ∈ Q, w e ≤ 1) (ht : 0 ≤ t)
    (X : Finset E → ℝ) (c : E → ℝ) (z : ℝ) (osc : ∀ e ∈ Q, ∀ H ⊆ Q, |X (insert e H)-X H| ≤ c e)
    (small : ∀ e ∈ Q, t*c e ≤ 1) :
    prob Q w (fun H => z ≤ |X H - expect Q w X|) ≤ 2*Real.exp ((∑ e ∈ Q, (t*c e)^2) -t*z) := by
  classical
  let m := expect Q w X
  let stat := fun H => Real.exp (t*(X H-m)) + Real.exp ((-t)*(X H-m))
  have centered (a : ℝ) (ha : ∀ e ∈ Q, |a| *c e ≤ 1) :
      expect Q w (fun H => Real.exp (a*(X H-m))) ≤ Real.exp (∑ e ∈ Q, (a*c e)^2) := by
    have heq (H : Finset E) : Real.exp (a*(X H-m)) = Real.exp (-(a*m))*Real.exp (a*X H) := by
      rw [← Real.exp_add]; congr 1; ring
    simp_rw [heq]; rw [expect_const_mul]
    apply (mul_le_mul_of_nonneg_left (bounded_differences_mgf Q lo hi X c osc ha) (Real.exp_pos _).le).trans
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; dsimp [m]; linarith
  have negTilt := centered (-t) (by simpa [abs_of_nonneg ht] using small)
  have posTilt := centered t (by simpa [abs_of_nonneg ht] using small)
  simp only [neg_mul, neg_sq] at negTilt
  have hupper : expect Q w stat ≤ 2*Real.exp (∑ e ∈ Q, (t*c e)^2) := by
    dsimp only [stat]; rw [expect_add]; simp only [neg_mul]; linarith only [posTilt,negTilt]
  have mark := event_bound Q lo hi (fun H => z ≤ |X H-m|) stat (Real.exp (t*z))
    (by intro H _; dsimp [stat]; positivity) (by
      intro H _ hh
      rcases abs_choice (X H-m) with eq | eq
      · have h := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hh.trans_eq eq) ht)
        dsimp [stat]; linarith only [h,(Real.exp_pos ((-t)*(X H-m))).le]
      · have h := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hh.trans_eq eq) ht)
        dsimp [stat]; rw [neg_mul, ← mul_neg]; linarith only [h,(Real.exp_pos (t*(X H-m))).le])
  rw [Real.exp_sub, ← mul_div_assoc, le_div_iff₀ (Real.exp_pos _)]
  simpa [m,mul_comm] using mark.trans hupper

/-- One draw satisfies all tolerances whenever the sum of the individual tail bounds
is less than one. The tilts and sensitivities may depend on the statistic. -/
theorem exists_simultaneous {I : Type*} (Q : Finset E) {w : E → ℝ}
    (lo : ∀ e ∈ Q, 0 ≤ w e) (hi : ∀ e ∈ Q, w e ≤ 1)
    (tests : Finset I) (X : I → Finset E → ℝ) (c : I → E → ℝ) (t z : I → ℝ)
    (tilt : ∀ i ∈ tests, 0 ≤ t i)
    (osc : ∀ i ∈ tests, ∀ e ∈ Q, ∀ H ⊆ Q, |X i (insert e H)-X i H| ≤ c i e)
    (small : ∀ i ∈ tests, ∀ e ∈ Q, t i*c i e ≤ 1)
    (budget : (∑ i ∈ tests, 2*Real.exp ((∑ e ∈ Q, (t i*c i e)^2)-t i*z i)) < 1) :
    ∃ H ⊆ Q, ∀ i ∈ tests, |X i H-expect Q w (X i)| < z i := by
  classical
  by_contra! bad
  let A (i : I) (H : Finset E) := if z i ≤ |X i H-expect Q w (X i)| then (1:ℝ) else 0
  have h := expect_mono Q lo hi (X := fun _ => 1) (Y := fun H => ∑ i ∈ tests, A i H) (by
    intro H hH
    obtain ⟨i,hi',h⟩ := bad H hH
    have one : A i H = 1 := ite_eq_left h
    rw [← one]
    exact Finset.single_le_sum (f := fun j => A j H) (fun j _ => by dsimp [A]; split <;> norm_num) hi')
  rw [expect_const] at h
  have eq : expect Q w (fun H => ∑ i ∈ tests, A i H) = ∑ i ∈ tests, expect Q w (A i) := by
    simp only [expect,Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [eq] at h
  refine (h.trans (Finset.sum_le_sum (fun i hI => ?_))).not_gt budget
  exact bounded_differences_tail Q lo hi (tilt i hI) (X i) (c i) (z i) (osc i hI) (small i hI)

end DesignThresholds.VariableBernoulli
