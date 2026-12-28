module

public import DesignThresholds.TensorModes
public import DesignThresholds.GraphPoincare

@[expose] public section

/-! Poincaré and the contraction property of coordinate averaging compared with
the actual endpoint-difference and vertex-unit columns. -/
noncomputable section
namespace DesignThresholds.PartiteBox.Tensor
open Finset Matrix
open scoped Classical
variable {ι V E : Type*} [Fintype ι] [Fintype V] [Fintype E]

private def paddedMode (S : Finset ι) (i : ι) (v : V) : E ⊕ V → ℝ
  | .inl _ => 0
  | .inr w => mode S i v w

private def boxAxis (ends : E → V × V) (S : Finset ι) (i : ι) (v : V) (c : E ⊕ V) : ℝ :=
  if (i ∈ S ↔ c.isLeft) then (entry ends v c : ℝ) else 0

omit [Fintype ι] in
private theorem one_axis [Nonempty V] (ends : E → V × V) {a : ℝ} (ap : 0 < a)
    (expands : ∀ T : Finset V, 2*T.card ≤ Fintype.card V → a*T.card ≤ ((cut ends T).card : ℝ))
    (S : Finset ι) (i : ι) (g : V → ℝ) :
    ∑ w : E ⊕ V, |∑ v, g v * paddedMode S i v w| ≤
      max 1 (2/a) * ∑ w, |∑ v, g v * boxAxis ends S i v w| := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [paddedMode, mul_zero, sum_const_zero, abs_zero, zero_add]
  have unit (w : V) : ∑ v, g v * unitAt v w = g w := by simp [unitAt,mul_ite]
  by_cases active : i ∈ S
  · have row (e : E) : ∑ v, g v * boxAxis ends S i v (.inl e) = g (ends e).2 - g (ends e).1 := by
      simp [boxAxis,entry,active,mul_sub,Int.cast_ite,mul_ite,sum_sub_distrib]
    have zero (w : V) : ∑ v, g v * boxAxis ends S i v (.inr w) = 0 := by simp [boxAxis,active]
    simp_rw [row,zero,abs_zero,sum_const_zero,add_zero]
    simp only [mode,ite_eq_left active,mul_sub,sum_sub_distrib,unit,← div_eq_mul_inv,← sum_div]
    have eq : variation ends g = ∑ e, |g (ends e).2-g (ends e).1| := by
      unfold variation
      exact sum_congr rfl fun e _ => abs_sub_comm .. 
    refine (poincare ends ap expands g).trans ?_
    rw [eq]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (sum_nonneg fun _ _ => abs_nonneg _)
  · have row (w : V) : ∑ v, g v * boxAxis ends S i v (.inr w) = g w := by
      simp [boxAxis,entry,active,Int.cast_ite,mul_ite]
    have zero (e : E) : ∑ v, g v * boxAxis ends S i v (.inl e) = 0 := by simp [boxAxis,active]
    simp_rw [row,zero,abs_zero,sum_const_zero,zero_add]
    simp only [mode,ite_eq_right active,← sum_mul,sum_const,card_univ,nsmul_eq_mul,abs_mul,
      abs_inv,abs_of_nonneg (Nat.cast_nonneg (Fintype.card V) (α := ℝ))]
    have mp : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    calc (Fintype.card V : ℝ) * |∑ v, g v| * (Fintype.card V : ℝ)⁻¹ = |∑ v,g v| := by field_simp
         _ ≤ _ := (abs_sum_le_sum_abs ..).trans (le_mul_of_one_le_left (sum_nonneg fun _ _ => abs_nonneg _) (le_max_left ..))

/-- Unmasked matrix entry with no restriction on the edge slots. -/
def allEntry (ends : E → V × V) (f : (ι → V) → ℝ) (c : ι → E ⊕ V) : ℝ :=
  ∑ v, f v * ∏ j, (entry ends (v j) (c j) : ℝ)

theorem mode_cost [Nonempty V] (ends : E → V × V) {a : ℝ} (ap : 0 < a)
    (expands : ∀ T : Finset V, 2*T.card ≤ Fintype.card V → a*T.card ≤ ((cut ends T).card : ℝ))
    (S : Finset ι) (f : (ι → V) → ℝ) :
    ∑ v, |transform (mode S) f v| ≤ (max 1 (2/a))^Fintype.card ι *
      ∑ c ∈ univ.filter (fun c : ι → E ⊕ V => axes c = S), |allEntry ends f c| := by
  let emb : (ι → V) ↪ (ι → E ⊕ V) := ⟨fun v j => Sum.inr (v j), fun _ _ eq =>
    funext fun j => Sum.inr.inj (congrFun eq j)⟩
  have left : ∑ v, |transform (mode S) f v| ≤ ∑ c : ι → E ⊕ V, |transform (paddedMode S) f c| := by
    calc _ = ∑ c ∈ univ.map emb, |transform (paddedMode S) f c| := by rw [sum_map]; rfl
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _
  have entries (c : ι → E ⊕ V) : transform (boxAxis ends S) f c =
      if axes c = S then allEntry ends f c else 0 := by
    have eq : (∀ i, i ∈ S ↔ (c i).isLeft) ↔ axes c = S := by
      simp only [Finset.ext_iff, axes, mem_filter, mem_univ, true_and]
      exact forall_congr' fun _ => iff_comm
    unfold transform
    simp only [boxAxis,Fintype.prod_ite_zero,eq,mul_ite,mul_zero]
    split_ifs <;> simp [allEntry]
  have bound := compare (fun i => paddedMode S i) (boxAxis ends S) f
    ((zero_le_one.trans (le_max_left ..)) : 0 ≤ max 1 (2/a)) (one_axis ends ap expands S)
  apply (left.trans bound).trans_eq
  congr 1
  simp_rw [entries]
  rw [sum_filter]
  exact sum_congr rfl fun c _ => by by_cases h : axes c = S <;> simp [h]

end DesignThresholds.PartiteBox.Tensor
