module

public import DesignThresholds.FreshSteps
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! Exposing history-dependent sets of previously unread Bernoulli coordinates.
The law on the full set of coordinates is sampled once, including unused bits. -/
noncomputable section
open Classical
namespace DesignThresholds.Bernoulli
variable {E S : Type*} [DecidableEq E]

/-- A step chooses its coordinates from the current state, then sees their
outcomes. A stopped state may choose the empty pool and record no failure. -/
structure Exposure (E S : Type*) where
  pool : S → Finset E
  fails : S → Finset E → Prop
  advance : S → Finset E → S

namespace Exposure
variable (A : Exposure E S)

def count : ℕ → S → Finset E → ℕ
  | 0, _, _ => 0
  | k+1, s, H =>
    (if A.fails s (H ∩ A.pool s) then 1 else 0) +
      count k (A.advance s (H ∩ A.pool s)) (H \ A.pool s)

/-- Every reachable next pool belongs to the unread part of the original
experiment. The failure bound is tested under the ordinary local product law. -/
def Fresh (p δ : ℝ) : ℕ → S → Finset E → Prop
  | 0, _, _ => True
  | k+1, s, Q => A.pool s ⊆ Q ∧ prob (A.pool s) p (A.fails s) ≤ δ ∧
    ∀ B ⊆ A.pool s, Fresh p δ k (A.advance s B) (Q \ A.pool s)

theorem count_mono (s : S) (H : Finset E) : Monotone (fun k => A.count k s H) := by
  apply monotone_nat_of_le_succ
  intro k
  induction k generalizing s H with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    change _ + _ ≤ _ + _
    exact Nat.add_le_add_left (ih _ _) _

/-- The independent fresh-pool bound controls the moment under the single
pre-generated product, even when the queried domains depend on earlier outcomes. -/
theorem moment {k : ℕ} {s : S} {Q : Finset E} {p δ t : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ht : 0 ≤ t) (hf : A.Fresh p δ k s Q) :
    expect Q p (fun H => Real.exp (t * A.count k s H)) ≤
      Real.exp (k * ((Real.exp t-1)*δ)) := by
  induction k generalizing s Q with
  | zero => simp [count,expect_const]
  | succ k ih =>
    obtain ⟨sub,rate,next⟩ := hf
    let step := fun B => if A.fails s B then Real.exp t else 1
    let tail := Real.exp (k * ((Real.exp t-1)*δ))
    have split := expect_union (A.pool s) (Q \ A.pool s) Finset.disjoint_sdiff p
      (fun H => Real.exp (t * A.count (k+1) s H))
    rw [Finset.union_sdiff_of_subset sub] at split
    rw [split]
    have atB (B : Finset E) (hB : B ⊆ A.pool s) :
        expect (Q \ A.pool s) p (fun K => Real.exp (t*A.count (k+1) s (B∪K))) ≤ step B*tail := by
      have same (K : Finset E) (hK : K ⊆ Q \ A.pool s) :
          Real.exp (t*A.count (k+1) s (B∪K)) =
            step B*Real.exp (t*A.count k (A.advance s B) K) := by
        have dis : Disjoint K (A.pool s) := Finset.disjoint_left.mpr fun {_} hx =>
          (Finset.mem_sdiff.mp (hK hx)).2
        have cut : (B ∪ K) ∩ A.pool s = B := by
          rw [Finset.union_inter_distrib_right,Finset.inter_eq_left.mpr hB,
            Finset.disjoint_iff_inter_eq_empty.mp dis,Finset.union_empty]
        have untouched : (B ∪ K) \ A.pool s = K := by
          ext e
          simp only [Finset.mem_sdiff,Finset.mem_union]
          exact ⟨fun ⟨h,hn⟩ => h.resolve_left (hn ∘ @hB _),fun h =>
            ⟨Or.inr h,(Finset.mem_sdiff.mp (hK h)).2⟩⟩
        simp only [count,cut,untouched,Nat.cast_add,mul_add,Real.exp_add]
        by_cases h : A.fails s B <;> simp [step,h]
      rw [expect_congr p same,expect_const_mul]
      exact mul_le_mul_of_nonneg_left (ih (next B hB)) (by dsimp [step]; split <;> positivity)
    apply (expect_mono (A.pool s) hp hp' atB).trans
    rw [expect_mul_const]
    have stepMean : expect (A.pool s) p step ≤ Real.exp ((Real.exp t-1)*δ) := by
      have point (B : Finset E) : step B = 1+(Real.exp t-1)*(if A.fails s B then 1 else 0) := by
        by_cases h : A.fails s B <;> simp [step,h]
      rw [funext point,expect_add,expect_const,expect_const_mul,expect_indicator]
      have non := sub_nonneg.mpr (Real.one_le_exp ht)
      linarith only [mul_le_mul_of_nonneg_left rate non,Real.add_one_le_exp ((Real.exp t-1)*δ)]
    apply (mul_le_mul_of_nonneg_right stepMean (Real.exp_pos _).le).trans_eq
    rw [← Real.exp_add,Nat.cast_succ]
    congr 1
    ring

/-- Finite Azuma-scale upper bound for all prefixes, with the actual
noncentered count and the same mean budget as in §8. -/
theorem prefix_tail {k : ℕ} {s : S} {Q : Finset E} {p δ t z : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hf : A.Fresh p δ k s Q) :
    prob Q p (fun H => ∃ l ≤ k, k*δ+z ≤ A.count l s H) ≤ Real.exp (k*t^2-t*z) := by
  let event := fun H => ∃ l ≤ k, k*δ+z ≤ A.count l s H
  have mark := event_bound Q hp hp' event (fun H => Real.exp (t*A.count k s H))
    (Real.exp (t*(k*δ+z))) (fun _ _ => (Real.exp_pos _).le) (by
      rintro H _ ⟨l,hl,h⟩
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (h.trans (Nat.cast_le.mpr (A.count_mono s H hl))) ht))
  have taylor := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (x := t) (by rwa [abs_of_nonneg ht]))
  have coeff : (Real.exp t-1)*δ ≤ t*δ+t^2 := by
    linarith only [mul_le_mul_of_nonneg_right (show Real.exp t-1 ≤ t+t^2 by linarith only [taylor]) hδ,
      mul_le_mul_of_nonneg_left hδ' (sq_nonneg t)]
  apply le_of_mul_le_mul_left (a := Real.exp (t*(k*δ+z))) _ (Real.exp_pos _)
  apply (mark.trans (A.moment hp hp' ht hf)).trans
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left coeff (Nat.cast_nonneg k)]

/-- With at most k attempts and k ≤ B, every prefix fits the prescribed mean
budget plus z, outside an event of probability exp(−z²/(4B)). -/
theorem prefix_azuma {k : ℕ} {s : S} {Q : Finset E} {p δ B z : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hf : A.Fresh p δ k s Q)
    (hB : 0 < B) (cap : (k:ℝ) ≤ B) (hz : 0 ≤ z) (hz' : z ≤ 2*B) :
    prob Q p (fun H => ∃ l ≤ k, k*δ+z ≤ A.count l s H) ≤ Real.exp (-(z^2)/(4*B)) := by
  let t := z/(2*B)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht' : t ≤ 1 := (div_le_one (by positivity)).mpr hz'
  apply (A.prefix_tail hp hp' ht ht' hδ hδ' hf).trans
  apply Real.exp_le_exp.mpr
  calc _ ≤ B*t^2-t*z := by gcongr
       _ = _ := by dsimp [t]; field_simp; ring

end Exposure
end DesignThresholds.Bernoulli
