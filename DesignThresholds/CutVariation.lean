module

public import Mathlib.Data.Finset.Max
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

/-! From cut inequalities to the counting-norm Poincaré inequality used
in Appendix A. Oriented edges may be indexed with multiplicity. -/
noncomputable section
namespace DesignThresholds.PartiteBox
open Finset
open scoped Classical

variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]

def cross (S : Finset V) (e : V×V) : Prop := (e.1∈S ∧ e.2∉S) ∨ (e.1∉S ∧ e.2∈S)
def cut (ends : E→V×V) (S : Finset V) := univ.filter (fun e => cross S (ends e))
def variation (ends : E→V×V) (f : V→ℝ) := ∑ e,|f (ends e).1-f (ends e).2|

private theorem raise_min (ends : E→V×V) (f : V→ℝ) (a b : ℝ) (ab : a≤b)
    (gap : ∀ v,f v=a ∨ b≤f v) :
    variation ends f=variation ends (fun v => max b (f v))+
      (b-a)*(cut ends (univ.filter (fun v => f v=a))).card := by
  let S := univ.filter (fun v => f v=a)
  have row (u v : V) : |f u-f v|=|max b (f u)-max b (f v)|+(if cross S (u,v) then b-a else 0) := by
    by_cases hu : f u=a <;> by_cases hv : f v=a
    · simp [hu,hv,cross,S]
    · have hv' := (gap v).resolve_left hv
      simp only [cross,S,mem_filter,mem_univ,hu,hv,and_false,or_false,not_false_eq_true,
        and_self,if_true,max_eq_left ab,max_eq_right hv']
      rw [abs_of_nonpos (by linarith),abs_of_nonpos (by linarith)];ring
    · have hu' := (gap u).resolve_left hu
      simp only [cross,S,mem_filter,mem_univ,true_and,hu,hv,false_and,false_or,not_false_eq_true,
        and_self,if_true,max_eq_left ab,max_eq_right hu']
      rw [abs_of_nonneg (by linarith),abs_of_nonneg (by linarith)];ring
    · have hu' := (gap u).resolve_left hu
      have hv' := (gap v).resolve_left hv
      simp [cross,S,hu,hv,max_eq_right hu',max_eq_right hv']
  unfold variation
  rw [sum_congr rfl (fun e _ => row (ends e).1 (ends e).2),sum_add_distrib]
  congr 1
  simp only [←sum_filter,sum_const,nsmul_eq_mul,cut,S,mul_comm]

/-- Discrete coarea. A comparison on every vertex cut extends with the
same constant to the sums of absolute differences of every real function. -/
theorem cut_comparison (edges : E→V×V) (other : F→V×V) {C : ℝ}
    (cuts : ∀ S : Finset V,((cut edges S).card:ℝ)≤C*(cut other S).card) (f : V→ℝ) :
    variation edges f≤C*variation other f := by
  have all (values : Finset ℝ) : ∀ g : V→ℝ,(∀ v,g v∈values) → variation edges g≤C*variation other g := by
    induction values using Finset.induction_on_min with
    | empty =>
      intro g mem
      have zero (v : V) : g v=0 := (notMem_empty _ (mem v)).elim
      simp [variation,zero]
    | insert a s smaller ih =>
      intro g mem
      by_cases empty : s=∅
      · have eq (v : V) : g v=a := by simpa [empty] using mem v
        simp [variation,eq]
      have non := nonempty_iff_ne_empty.mpr empty
      let b := s.min' non
      have bm : b∈s := min'_mem _ _
      have ab := (smaller b bm).le
      have limits (v) := mem_insert.mp (mem v)
      have gap (v) : g v=a ∨ b≤g v := (limits v).imp_right (fun yes => min'_le _ _ yes)
      have inside (v) : max b (g v)∈s := by
        rcases limits v with hit|later
        · simpa [hit,max_eq_left ab] using bm
        · rw [max_eq_right (show b≤g v from min'_le _ _ later)];exact later
      have rest := ih (fun v => max b (g v)) inside
      have price := mul_le_mul_of_nonneg_left (cuts (univ.filter (fun v => g v=a))) (sub_nonneg.mpr ab)
      rw [raise_min edges g a b ab gap,raise_min other g a b ab gap]
      linarith only [rest,price]
  exact all (univ.image f) f (fun v => mem_image_of_mem f (mem_univ v))

end DesignThresholds.PartiteBox
