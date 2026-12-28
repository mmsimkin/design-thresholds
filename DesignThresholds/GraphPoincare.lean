module

public import DesignThresholds.CutVariation
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

/-! The counting-norm inequality on each graph in Appendix A. -/
noncomputable section
namespace DesignThresholds.PartiteBox
open Finset
open scoped Classical
variable {V E : Type*} [Fintype V] [Fintype E]

private theorem cross_pairs (S : Finset V) :
    (cut (id : V×V→V×V) S).card=2*S.card*(univ\S).card := by
  let T := univ\S
  have same : cut (id : V×V→V×V) S=(S×ˢT)∪(T×ˢS) := by ext ⟨u,v⟩;rw [cut,mem_filter]; simp [cross,T]
  have disj : Disjoint (S×ˢT) (T×ˢS) := disjoint_left.mpr (fun _ h t =>
    (mem_sdiff.mp (mem_product.mp t).1).2 (mem_product.mp h).1)
  rw [same,card_union_of_disjoint disj,card_product,card_product]
  dsimp only [T];ring

/-- Edge expansion with constant a on the smaller side implies the real
ℓ₁ Poincaré inequality with coefficient 2/a. Each indexed oriented edge
is counted once even if another index has the same endpoints. -/
theorem poincare [Nonempty V] (ends : E→V×V) {a : ℝ} (ap : 0<a)
    (expands : ∀ S : Finset V,2*S.card≤Fintype.card V → a*S.card≤((cut ends S).card:ℝ)) (f : V→ℝ) :
    ∑ v,|f v-(∑ w,f w)/(Fintype.card V:ℝ)|≤(2/a)*variation ends f := by
  let n := Fintype.card V
  have np : 0<(n:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have incidence (S : Finset V) : ((cut (id : V×V→V×V) S).card:ℝ)≤(2*(n:ℝ)/a)*(cut ends S).card := by
    let T := univ\S
    have total : T.card+S.card=n := by simpa [T,n] using card_sdiff_add_card_eq_card (subset_univ S)
    have ts : (T.card:ℝ)≤n := Nat.cast_le.mpr (by omega)
    have ss : (S.card:ℝ)≤n := Nat.cast_le.mpr (by omega)
    rw [cross_pairs,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    change 2*(S.card:ℝ)*T.card≤_
    rw [div_mul_eq_mul_div,le_div_iff₀ ap]
    by_cases half : 2*S.card≤n
    · have paid := expands S half
      nlinarith only [mul_le_mul_of_nonneg_left paid np.le,mul_le_mul_of_nonneg_left ts (mul_nonneg ap.le (Nat.cast_nonneg S.card))]
    · have same : cut ends T=cut ends S := by
        ext e; rw [cut, cut, mem_filter, mem_filter]; simp only [mem_univ,true_and,cross,T,mem_sdiff,not_not]; tauto
      have paid := expands T (by omega)
      rw [same] at paid
      nlinarith only [mul_le_mul_of_nonneg_left paid np.le,
        mul_le_mul_of_nonneg_left ss (mul_nonneg ap.le (Nat.cast_nonneg T.card))]
  have pair := cut_comparison (id : V×V→V×V) ends incidence f
  have atV (v : V) : |f v-(∑ w,f w)/(n:ℝ)| * (n:ℝ)≤∑ w,|f v-f w| := by
    have eq : (f v-(∑ w,f w)/(n:ℝ))*(n:ℝ)=∑ w,(f v-f w) := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ,sub_mul,div_mul_cancel₀ _ np.ne',mul_comm]
    rw [←abs_of_pos np,←abs_mul,abs_of_pos np,eq]
    exact abs_sum_le_sum_abs ..
  have agg := sum_le_sum (fun v (_ : v∈univ) => atV v)
  rw [←sum_mul] at agg
  have eq : variation (id : V×V→V×V) f=∑ v,∑ w,|f v-f w| := by
    unfold variation;rw [←univ_product_univ,sum_product];rfl
  rw [eq] at pair
  change _≤(2/a)*variation ends f
  apply (le_of_mul_le_mul_right _ np)
  apply (agg.trans pair).trans_eq
  ring

end DesignThresholds.PartiteBox
