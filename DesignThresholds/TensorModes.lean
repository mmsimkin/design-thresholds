module

public import DesignThresholds.TensorComparison

@[expose] public section

/-! The mean/centered coordinate decomposition and annihilation by zero marginals. -/

noncomputable section
namespace DesignThresholds.PartiteBox.Tensor
open Finset Matrix
open scoped Classical
variable {ι V : Type*} [Fintype ι] [Fintype V]

def unitAt (u v : V) : ℝ := if v = u then 1 else 0

def mode (S : Finset ι) (i : ι) (u v : V) : ℝ :=
  if i ∈ S then unitAt u v - (Fintype.card V : ℝ)⁻¹ else (Fintype.card V : ℝ)⁻¹

theorem sum_modes (f : (ι → V) → ℝ) (v : ι → V) :
    ∑ S : Finset ι, transform (mode S) f v = f v := by
  unfold transform
  rw [sum_comm]
  have resolve (u : ι → V) : ∑ S : Finset ι, ∏ i, mode S i (u i) (v i) =
      if u = v then 1 else 0 := by
    let a := (Fintype.card V : ℝ)⁻¹
    have factor (S : Finset ι) : ∏ i, mode S i (u i) (v i) =
        (∏ i ∈ S, (unitAt (u i) (v i) - a)) * ∏ _i ∈ Sᶜ, a := by
      simp only [mode, Finset.prod_ite, filter_univ_mem, filter_notMem_eq_sdiff, ← compl_eq_univ_sdiff, a]
    simp_rw [factor]
    rw [← Fintype.prod_add]
    simp only [sub_add_cancel,unitAt,Fintype.prod_ite_zero,prod_const_one]
    simp [funext_iff,eq_comm]
  simp_rw [← mul_sum, resolve, mul_ite, mul_one, mul_zero]
  simp

private theorem annihilate (x : (ι → V) → ℝ) (earlier : Finset (Finset ι))
    (zero : ZeroProjections earlier x) {J : Finset ι} (hJ : J ∈ earlier)
    (g : (ι → V) → ℝ) (same : ∀ v w : ι → V, (∀ i ∈ J, v i = w i) → g v = g w) :
    ∑ v, x v * g v = 0 := by
  let key (v : ι → V) (j : J) := v j
  rw [← sum_fiberwise univ key]
  apply sum_eq_zero
  intro u _
  let fiber := univ.filter (fun v : ι → V => key v = u)
  by_cases empty : fiber = ∅
  · change ∑ v ∈ fiber, _ = _
    rw [empty, sum_empty]
  obtain ⟨w,hw⟩ := nonempty_iff_ne_empty.mpr empty
  have flat (v : ι → V) (hv : v ∈ fiber) : g v = g w := by
    apply same
    intro j hj
    exact congrFun ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm) ⟨j,hj⟩
  change ∑ v ∈ fiber, _ = _
  calc ∑ v ∈ fiber, x v * g v = (∑ v ∈ fiber, x v) * g w := by
         rw [sum_mul]
         exact sum_congr rfl (fun v hv => by rw [flat v hv])
       _ = 0 := by rw [show ∑ v ∈ fiber, x v = 0 from zero J hJ u, zero_mul]

theorem excluded_mode (x f : (ι → V) → ℝ) (earlier : Finset (Finset ι))
    (zero : ZeroProjections earlier x) (S : Finset ι) (excluded : ¬ Admissible earlier S) :
    ∑ v, x v * transform (mode S) f v = 0 := by
  simp only [Admissible, not_forall, not_not, exists_prop] at excluded
  obtain ⟨J,hJ,hS⟩ := excluded
  apply annihilate x earlier zero hJ
  intro v w same
  apply sum_congr rfl
  intro u _
  congr 1
  apply prod_congr rfl
  intro j _
  by_cases h : j ∈ S
  · rw [same j (hS h)]
  · simp [mode,h]

end DesignThresholds.PartiteBox.Tensor
