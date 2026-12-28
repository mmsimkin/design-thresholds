module

public import DesignThresholds.BulkProduct
public import Mathlib.Tactic

@[expose] public section

/-! Simultaneous loads of independent bounded link contributions in Appendix A.3. -/
noncomputable section
namespace DesignThresholds.Bulk.Product
open Finset
open scoped Classical
variable {I T : Type*} [Fintype I] {Ω : I → Type*} [∀ i, Fintype (Ω i)]

/-- Exact simultaneous existence bound. An entire link is one independent
coordinate, allowing dependence between all tuples within the link. -/
theorem simultaneous_loads (L : Law Ω) (tests : Finset T) (X : T → ∀ i, Ω i → ℝ)
    (H : ℝ) (positive : 0 < H)
    (range : ∀ t ∈ tests, ∀ i o, 0 ≤ X t i o ∧ X t i o ≤ H) :
    ∃ o : ∀ i, Ω i, ∀ t ∈ tests, ∑ i, X t i (o i) ≤
      2 * ∑ i, mean L (X t) i + H * Real.log (tests.card + 1) := by
  let M : ℝ := tests.card + 1
  have mp : 0 < M := by dsimp [M]; positivity
  let mu (t : T) := ∑ i, mean L (X t) i
  let bad (t : T) (o : ∀ i, Ω i) := 2*mu t + H*Real.log M < ∑ i, X t i (o i)
  have single (t : T) (ht : t ∈ tests) : prob L (bad t) ≤ M⁻¹ := by
    have h := cylinder_tail L ∅ (fun _ => univ) (X t)
      (d := H) (t := H⁻¹) (gap := mu t/H + Real.log M)
      (fun i _ o => range t ht i o) (by rw [abs_of_pos (inv_pos.mpr positive),inv_mul_cancel₀ positive.ne'])
      (bad t) (fun o _ event => by
        simp only [sdiff_empty,sum_sub_distrib, ← div_eq_inv_mul]
        change mu t/H + Real.log M ≤ ((∑ i, X t i (o i)) - mu t) / H
        apply (le_div_iff₀ positive).mpr
        dsimp only [bad] at event
        rw [add_mul,div_mul_cancel₀ _ positive.ne']
        linarith)
    have eq : H⁻¹^2*H*(∑ i, mean L (X t) i) - (mu t/H + Real.log M) = -Real.log M := by
      dsimp [mu]; field_simp; ring
    simp only [cylinder,notMem_empty,false_implies,implies_true,true_and,cylinderMass,
      prod_empty,sdiff_empty,one_mul] at h
    rw [eq,Real.exp_neg,Real.exp_log mp] at h
    exact h
  by_contra! fail
  have all : (1:ℝ) = prob L (fun _ => True) := by
    simp only [prob,ite_true, ← Fintype.prod_sum,L.total,prod_const_one]
  have cover := prob_cover L tests (fun _ => True) bad (fun o _ => by
    obtain ⟨t,ht,out⟩ := fail o
    exact ⟨t,ht,out⟩)
  have cap := sum_le_sum (fun t ht => single t ht)
  rw [sum_const,nsmul_eq_mul] at cap
  have too := all.le.trans (cover.trans cap)
  have mt : (tests.card:ℝ) < M := by dsimp [M];linarith
  rw [← div_eq_mul_inv,le_div_iff₀ mp,one_mul] at too
  exact (not_lt_of_ge too) mt

end DesignThresholds.Bulk.Product
