module

public import DesignThresholds.TensorLocalSpan
public import DesignThresholds.TensorInteger
public import DesignThresholds.TensorDual
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-! The bounded graph cycles and endpoint relations span the full real kernel
of the admissible matrix. The path section is used in every coordinate. -/
noncomputable section
namespace DesignThresholds.PartiteBox.Tensor.Relations
open Finset Matrix
open scoped Classical
variable {ι V E J : Type*} [Fintype ι] [Fintype V] [Fintype E] [Fintype J]
  {earlier : Finset (Finset ι)} {ends : E → V × V} {base : V} {b : ℕ}

/-- Every real statistic annihilating the short relations is the restriction of
a row statistic on the original cells. -/
theorem row_statistic (cycles : Tower.CycleFamily ends J b) (P : Paths ends base)
    (g : Column V E earlier → ℝ) (ann : vecMul g (realMatrix (relation cycles)) = 0) :
    ∃ h : (ι → V) → ℝ, vecMul h (realMatrix (matrix ends earlier)) = g := by
  let h (x : ι → V) := ∑ d : ι → E ⊕ V, (∏ i, (P.coeff (x i) (d i):ℝ)) * extend g d
  refine ⟨h, funext fun c => ?_⟩
  have norm := reproduce (push P) (fun c => Admissible earlier (axes c)) (extend g)
    (fun _ hc _ _ nz => kept P hc nz) (local_normal cycles P g ann) c.val c.property
  rw [extend_col] at norm
  symm
  refine norm.trans ?_
  simp_rw [push,Fintype.prod_sum,prod_mul_distrib,sum_mul]
  rw [sum_comm]
  change _ = ∑ x, h x * ((∏ i, entry ends (x i) (c.val i) : ℤ) : ℝ)
  simp only [h,Int.cast_prod,sum_mul]
  apply sum_congr rfl
  intro v _
  exact sum_congr rfl fun d _ => by ring

/-- The graph cycles and endpoint decompositions span precisely what is required
in the rounding argument, even for loops and coincident oriented edges. -/
theorem span (cycles : Tower.CycleFamily ends J b) (P : Paths ends base)
    (z : Column V E earlier → ℝ) (zero : (realMatrix (matrix ends earlier)).mulVec z = 0) :
    ∃ y, (realMatrix (relation cycles)).mulVec y = z := by
  let W := realMatrix (relation (earlier := earlier) cycles)
  let A := LinearMap.range W.mulVecLin
  change z ∈ A
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff A z).mp
  intro φ hφ
  let g (c : Column V E earlier) := φ (Pi.single c 1)
  have value (u : Column V E earlier → ℝ) : φ u = g ⬝ᵥ u := by
    have expand : u = ∑ i, u i • (Pi.single i 1 : Column V E earlier → ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,mul_ite]
    calc φ u = φ (∑ i, u i • (Pi.single i 1 : Column V E earlier → ℝ)) := congrArg φ expand
         _ = g ⬝ᵥ u := by simp only [map_sum, map_smul, smul_eq_mul, dotProduct,g,mul_comm]
  have ann : vecMul g W = 0 := by
    ext j
    have hx : W.mulVec (Pi.single j 1) ∈ A := ⟨_,rfl⟩
    have hz := (Submodule.mem_dualAnnihilator φ).mp hφ _ hx
    rw [value,dotProduct_mulVec] at hz
    simpa [dotProduct,Pi.single_apply,mul_ite] using hz
  obtain ⟨h,defg⟩ := row_statistic cycles P g ann
  rw [value,←defg,←dotProduct_mulVec,zero,dotProduct_zero]

end DesignThresholds.PartiteBox.Tensor.Relations

namespace DesignThresholds.PartiteBox.Tensor
open Finset Tower
open scoped Classical
variable {ι V E J : Type*} [Fintype ι] [Fintype V] [Fintype E] [Fintype J]

/-- Finite integral box lemma for any graph supplied with its expansion,
integer path chains and bounded spanning cycle family. -/
theorem bounded_paths [Nonempty V] (ends : E → V × V) {a : ℝ} (ap : 0 < a)
    (expands : ∀ T : Finset V, 2*T.card ≤ Fintype.card V → a*T.card ≤ ((cut ends T).card : ℝ))
    {base : V} (P : Paths ends base) {b : ℕ} (cycles : CycleFamily ends J b)
    (earlier : Finset (Finset ι)) (x : (ι → V) → ℤ) (zero : ZeroProjections earlier x)
    {H : ℝ} (hp : 0 ≤ H) (bound : ∀ v, |(x v:ℝ)| ≤ H) :
    ∃ z : Column V E earlier → ℤ, (matrix ends earlier).mulVec z = x ∧
      ∀ c, |(z c:ℝ)| ≤ H * max 1 (2/a)^Fintype.card ι + 3 * (max b 3 : ℕ) := by
  obtain ⟨z,hz,hb⟩ := bounded_of_relations ends ap expands earlier x zero hp bound
    (Relations.relation cycles) (max b 3) 1 (Relations.support cycles) (Relations.unit cycles)
    (Relations.kernel cycles) (Relations.span cycles P) (integer_solution P earlier x zero)
  refine ⟨z,hz,?_⟩
  intro c
  simpa [Int.card_Icc] using hb c

/-- Appendix A.2 on the verified tower, uniformly over every finite rank,
every collection of earlier face intersections and every tower level. -/
theorem tower_box (k : ℕ) (earlier : Finset (Finset ι)) (x : (ι → (graph k).Node) → ℤ)
    (zero : ZeroProjections earlier x) {H : ℝ} (hp : 0 ≤ H) (bound : ∀ v, |(x v:ℝ)| ≤ H) :
    ∃ z : Column (graph k).Node (graph k).Edge earlier → ℤ,
      (matrix (graph k).ends earlier).mulVec z = x ∧
      ∀ c, |(z c:ℝ)| ≤ H * (50/3:ℝ)^Fintype.card ι + 12 := by
  let base := (graph k).top 0
  letI : Nonempty (graph k).Node := ⟨base⟩
  let p := connected_paths (graph k).ends base (graph_connected k base)
  obtain ⟨z,hz,hb⟩ := bounded_paths _ (show 0 < (3/25:ℝ) by norm_num)
    (graph_expansion k) p (graph k).cycles earlier x zero hp bound
  refine ⟨z,hz,fun c => ?_⟩
  convert hb c using 2 <;> norm_num

end DesignThresholds.PartiteBox.Tensor
