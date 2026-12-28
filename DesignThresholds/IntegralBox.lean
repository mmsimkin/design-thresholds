module

public import DesignThresholds.BoxRounding
public import DesignThresholds.BoxSeparation

@[expose] public section

/-! Quantitative passage from real box duality and an integral particular
solution to a bounded integral solution. The graph-dependent hypotheses
are exact kernel relations and their spanning property over the reals. -/
noncomputable section
namespace DesignThresholds.PartiteBox
open Finset Matrix
open scoped Classical
variable {P I J : Type*} [Fintype P] [Fintype I] [Fintype J]

def realMatrix {K L : Type*} (M : Matrix K L ℤ) : Matrix K L ℝ := M.map ((↑) : ℤ→ℝ)

private theorem cast_action {K L : Type*} [Fintype L] (M : Matrix K L ℤ) (z : L→ℤ) (i : K) :
    (M.mulVec z i:ℝ)=(realMatrix M).mulVec (fun j => (z j:ℝ)) i := by
  simp [realMatrix,mulVec,dotProduct]

/-- Finite form of the rounding step in Lemma 12. The uniform additive
error depends only on the column support and coefficient bounds, including
when the number of rows or relations varies with the host size. -/
theorem bounded_integral (U : Matrix P I ℤ) (W : Matrix I J ℤ) (b : P→ℤ) {C : ℝ} (cp : 0≤C)
    (t K : ℕ) (sparse : ∀ j,(univ.filter (fun i => W i j≠0)).card≤t)
    (height : ∀ i j,|W i j|≤K) (kernel : U*W=0)
    (span : ∀ v : I→ℝ,(realMatrix U).mulVec v=0 → ∃ x : J→ℝ,(realMatrix W).mulVec x=v)
    (integral : ∃ z : I→ℤ,U.mulVec z=b)
    (dual : ∀ f : P→ℝ,|f ⬝ᵥ (fun i => (b i:ℝ))|≤C*∑ j,|vecMul f (realMatrix U) j|) :
    ∃ z : I→ℤ,U.mulVec z=b ∧ ∀ i,|(z i:ℝ)|≤C+((Icc (-(K:ℤ)) K).card:ℝ)*K*t := by
  obtain ⟨u,sol,bounded⟩ := (real_box (realMatrix U) (fun i => (b i:ℝ)) cp).mpr dual
  obtain ⟨z₀,base⟩ := integral
  let y₀ (i : I) := (z₀ i:ℝ)
  have baseR : (realMatrix U).mulVec y₀=fun k => (b k:ℝ) := by
    funext k
    exact (cast_action U z₀ k).symm.trans (congrArg (fun g : P→ℤ => (g k:ℝ)) base)
  obtain ⟨x,rep⟩ := span (u-y₀) (by rw [mulVec_sub,baseR,sol,sub_self])
  obtain ⟨coeff,round⟩ := round_relations W t K sparse height x
  let z := z₀+W.mulVec coeff
  refine ⟨z,?_,?_⟩
  · dsimp only [z];rw [mulVec_add,mulVec_mulVec,kernel,zero_mulVec,add_zero,base]
  intro i
  let err := ∑ j,(W i j:ℝ)*((coeff j:ℝ)-x j)
  have row : (∑ j,(W i j:ℝ)*x j)=u i-(z₀ i:ℝ) := congrFun rep i
  have delta : (z i:ℝ)=u i+err := by
    change (↑(z₀ i+W.mulVec coeff i):ℝ)=u i+_
    rw [Int.cast_add,cast_action]
    change (z₀ i:ℝ)+(∑ j,(W i j:ℝ)*(coeff j:ℝ))=u i+_
    simp only [err,mul_sub,sum_sub_distrib,row]
    ring
  rw [delta]
  exact (abs_add_le ..).trans (add_le_add (bounded i) (round i))

end DesignThresholds.PartiteBox
