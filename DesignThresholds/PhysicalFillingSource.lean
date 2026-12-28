module

public import DesignThresholds.PhysicalListBounds

@[expose] public section

/-! Physical templates can use the folded occurrence list and the actual face
set together. The single output tolerance controls both source populations
at all ranks below the design rank. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset
open scoped Classical

/-- The source input for the copy placement of Appendix A.4. The face part
uses the actual indicator of X. The block part counts every signed-list
occurrence separately even when multiple blocks acquired identical labels
under the bounded-fiber collapse. -/
theorem physical_source_list (q h : ℕ) (room : h<q) (ξ : ℝ) (xp : 0<ξ) :
    ∃ ε : ℝ, 0<ε ∧ ε≤ξ ∧ ∃ N : ℕ, ∀ n≥N, ∀ [NeZero n],
    ∀ X : Finset (Finset (Fin q×Fin n)), X⊆partite q n (h+1) →
      (∀ T∈partite q n h,(degree X T:ℝ)≤ε*n) →
      ∃ L : (Fin q→Fin n)→ℕ,Fills (h+1) (faceCapacity X) L ∧
        (∀ C : Finset (Fin q×Fin n),C.card≤h →
            ((univ.filter (fun t : UnitIndex L => C⊆listBlock t)).card:ℝ) ≤ ξ*(n:ℝ)^(h+1-C.card)) ∧
        (∀ C : Finset (Fin q×Fin n),C.card≤h →
            (degree X C:ℝ)≤ξ*(n:ℝ)^(h+1-C.card)) ∧
        ∀ C : Finset (Fin q×Fin n),C.card=h+1 →
          ((univ.filter (fun t : UnitIndex L => C⊆listBlock t)).card:ℝ) ≤
            ((h+3:ℕ):ℝ)^(h+1)*(Real.log n)^(3*(h+1)-1) := by
  let b : ℝ := (h+3:ℕ)
  have b1 : 1≤b := by dsimp [b];exact_mod_cast (show 1≤h+3 by omega)
  have q1 : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  let M := (q:ℝ)^h*b^h
  have M1 : 1≤M := one_le_mul_of_one_le_of_one_le (one_le_pow₀ q1) (one_le_pow₀ b1)
  have Mp : 0<M := zero_lt_one.trans_le M1
  let γ := ξ/M
  have gp : 0<γ := div_pos xp Mp
  have use : M*γ=ξ := by dsimp only [γ];field_simp
  have gξ : γ≤ξ := by
    rw [←use];exact le_mul_of_one_le_left gp.le M1
  obtain ⟨α,ap,work⟩ := sparse_list q (h+1) (by omega) (by omega) γ gp
  obtain ⟨N,all⟩ := work 1
  let ε := min α γ
  refine ⟨ε,lt_min ap gp,(min_le_right ..).trans gξ,max N 1,?_⟩
  intro n hn _ X leg cap
  have nn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have input : RidgeCap h (faceCapacity X) (α*n) := physical_capacity_ridge h X
    (fun T ht => (cap T ht).trans (mul_le_mul_of_nonneg_right (min_le_left ..) nn))
  obtain ⟨L,fill,ridge,peak,_,_⟩ := all n ((le_max_left ..).trans hn) (Fin q) (Fin n) (Fintype.card_fin _) (Fintype.card_fin _)
    (faceCapacity X) (by simpa using input) (fun T _ u => by simp [faceCapacity];split <;> omega)
  let P := (Real.log n)^(3*(h+1)-1)
  have logs : 0≤P := pow_nonneg (Real.log_nonneg (by exact_mod_cast (show 1≤n by omega))) _
  obtain ⟨B,valid,low,high⟩ := collapse_list (h+1) (h+1+1) n (by omega) (Fintype.card_fin n) (faceCapacity X) L (mul_nonneg gp.le nn) logs fill ridge peak
  have lower : ListDegree h B ((b^h*γ)*n) := by simpa only [Nat.add_sub_cancel,mul_assoc,b] using low
  have heights : ListDegree (h+1) B (b^(h+1)*P) := high
  refine ⟨B,valid,fun C small => ?_,fun C small => ?_,
    fun C rank => occurrence_rank (h+1) B (mul_nonneg (pow_nonneg (zero_le_one.trans b1) _) logs) heights C rank⟩
  · have a := occurrence_below_ridge h (by omega) room.le B (mul_nonneg (pow_nonneg (zero_le_one.trans b1) _) gp.le) lower C small
    have price : (q:ℝ)^h*(b^h*γ)=ξ := by rw [←mul_assoc];exact use
    rwa [price] at a
  · have a := PartiteLift.ridge_down leg (Nat.le_succ _) (lt_min ap gp).le cap (by omega) C small
    have price : (q:ℝ)^h*ε≤ξ := calc
      _ ≤ (q:ℝ)^h*γ := mul_le_mul_of_nonneg_left (min_le_right ..) (pow_nonneg (zero_le_one.trans q1) _)
      _ ≤ M*γ := mul_le_mul_of_nonneg_right (by
        dsimp only [M]; exact le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans q1) _) (one_le_pow₀ b1)) gp.le
      _ = ξ := use
    exact a.trans (mul_le_mul_of_nonneg_right price (pow_nonneg nn _))

end DesignThresholds.PartiteList
