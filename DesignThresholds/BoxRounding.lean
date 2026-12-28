module

public import RefinedAbsorption.BeckFiala

@[expose] public section

/-! Weighted integral rounding of the sparse relations in Appendix A.
The unweighted simultaneous rounding theorem is Traverso Gianini's
RefinedAbsorption.beck_fiala. The coefficient-class reduction and the
application to an integral system are local. -/
noncomputable section
namespace DesignThresholds.PartiteBox
open Finset
open scoped Classical
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]

/-- Bounded integer coefficient classes turn each row into a bounded family
of unweighted tests. Each variable participates in at most one nonzero
class per row. The rounding error is uniform in both matrix dimensions. -/
theorem round_relations (w : I→J→ℤ) (t K : ℕ)
    (sparse : ∀ j,(univ.filter (fun i => w i j≠0)).card≤t)
    (height : ∀ i j,|w i j|≤K) (x : J→ℝ) :
    ∃ z : J→ℤ,∀ i, |∑ j,(w i j:ℝ)*((z j:ℝ)-x j)|≤
      ((Icc (-(K:ℤ)) K).card:ℝ)*K*t := by
  let weights := (Icc (-(K:ℤ)) K).erase 0
  let rows := (univ : Finset I) ×ˢ weights
  let tests (r : I×ℤ) := univ.filter (fun j => w r.1 j=r.2)
  have participating (j : J) : (rows.filter (fun r => j∈tests r)).card≤t := by
    apply le_trans _ (sparse j)
    apply card_le_card_of_injOn Prod.fst
    · intro r h
      obtain ⟨mem,hit⟩ := mem_filter.mp h
      have nz := (mem_erase.mp (mem_product.mp mem).2).1
      exact mem_filter.mpr ⟨mem_univ _,fun zero => nz ((mem_filter.mp hit).2.symm.trans zero)⟩
    · intro a ha b hb eq
      apply Prod.ext eq
      exact (mem_filter.mp (mem_filter.mp ha).2).2.symm.trans ((congrArg (fun i => w i j) eq).trans
        (mem_filter.mp (mem_filter.mp hb).2).2)
  let frac (j : J) := x j-(⌊x j⌋:ℝ)
  obtain ⟨y,bit,error⟩ := RefinedAbsorption.beck_fiala rows tests t participating frac (fun j =>
    ⟨sub_nonneg.mpr (Int.floor_le _),(Int.fract_lt_one (x j)).le⟩)
  let z (j : J) : ℤ := ⌊x j⌋ + if y j=1 then 1 else 0
  let err (j : J) := (z j:ℝ)-x j
  have diff (r) (hr : r∈rows) (j) (hj : j∈tests r) : err j=y j-frac j := by
    obtain zero|one := bit j (mem_biUnion.mpr ⟨r,hr,hj⟩)
    · simp only [err,z,zero,zero_ne_one,if_false,Int.cast_add,Int.cast_zero,add_zero,frac];ring
    · simp only [err,z,one,if_true,Int.cast_add,Int.cast_one,frac];ring
  refine ⟨z,?_⟩
  intro i
  have total : ∑ k∈weights,(k:ℝ)*(∑ j∈tests (i,k),err j)=∑ j,(w i j:ℝ)*err j := by
    simp only [tests,sum_filter,mul_sum,mul_ite,mul_zero]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    by_cases zero : w i j=0
    · simp [zero,weights]
    have inW : w i j∈weights := mem_erase.mpr ⟨zero,mem_Icc.mpr (abs_le.mp (height i j))⟩
    simp [inW]
  change |∑ j,(w i j:ℝ)*err j|≤_
  rw [←total]
  apply (abs_sum_le_sum_abs ..).trans
  have each (k : ℤ) (hk : k∈weights) : |(k:ℝ)*∑ j∈tests (i,k),err j|≤(K:ℝ)*t := by
    have row : (i,k)∈rows := mem_product.mpr ⟨mem_univ _,hk⟩
    have absK := abs_le.mpr (mem_Icc.mp (mem_of_mem_erase hk))
    rw [abs_mul,sum_congr rfl (diff (i,k) row)]
    exact mul_le_mul (by exact_mod_cast absK) (error _ row) (abs_nonneg _) (Nat.cast_nonneg _)
  refine (sum_le_sum each).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (erase_subset ..))) (by positivity)

end DesignThresholds.PartiteBox
