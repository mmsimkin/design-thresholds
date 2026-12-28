module

public import DesignThresholds.SignedCorners

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Reduce peaks using signed full boxes chosen before the target is seen.
The residual norm is bounded by the total load of the nondistinguished
corners, independently of both the original peak and the part size. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset PartiteBox
open scoped Classical
variable {A V K : Type*} [Fintype A] [Fintype V]
local notation "Cell" => A→V

def peakBox (u v : Cell) : Box A V := ⟨u,v,univ⟩

def Box.value (b : Box A V) (w : Cell) : ℤ := ∑ S : Finset A,if b.vertex S=w then b.sign S else 0

theorem Box.partial_sum (b : Box A V) (I : Finset A) (w : Cell) :
    (∑ x∈univ.filter (fun v : Cell => Peaks.agrees I v w),b.value x)=
      ∑ S : Finset A,if Peaks.agrees I (b.vertex S) w then b.sign S else 0 := by
  simp only [Box.value]
  rw [sum_comm]
  simp

omit [Fintype V] in
theorem peak_residual (tokens : Finset K) (cell alt : K→Cell) (z : K→ℤ)
    (unit : ∀ t∈tokens,|z t|≤1) (x : Cell→ℤ)
    (matchSum : ∀ w, ∑ t∈tokens,(if cell t=w then z t else 0)=x w)
    (B : ℕ) (cap : ∀ S : Finset A,S.Nonempty → ∀ w,Peaks.load tokens cell alt S w≤B) (w : Cell) :
    |x w-∑ t∈tokens,z t*(peakBox (cell t) (alt t)).value w|≤(2^Fintype.card A*B:ℕ) := by
  let term (S : Finset A) (t : K) :=
    if Peaks.corner S (cell t) (alt t)=w then z t*(peakBox (cell t) (alt t)).sign S else 0
  let contrib (S : Finset A) := ∑ t∈tokens,term S t
  have balance : (∑ t∈tokens,z t*(peakBox (cell t) (alt t)).value w)=∑ S,contrib S := by
    unfold Box.value contrib
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    simp [mul_sum,mul_ite,term,Box.vertex,peakBox]
  have distinguished : contrib ∅=x w := by
    convert matchSum w using 1
    apply sum_congr rfl
    intro t _
    have old : Peaks.corner ∅ (cell t) (alt t)=cell t := by funext i;simp [Peaks.corner]
    simp [term,peakBox,Box.sign,old]
  let rest := (univ : Finset (Finset A)).erase ∅
  have split := sum_erase_add (s:=(univ : Finset (Finset A))) contrib (mem_univ ∅)
  rw [balance,←split,distinguished]
  have cancel : x w-((∑ S∈rest,contrib S)+x w)= -(∑ S∈rest,contrib S) := by ring
  rw [cancel,abs_neg]
  apply (abs_sum_le_sum_abs ..).trans
  have per (S) (hS : S∈rest) : |contrib S|≤B := by
    apply (abs_sum_le_sum_abs ..).trans
    have count := cap S (nonempty_iff_ne_empty.mpr (mem_erase.mp hS).1) w
    apply le_trans _ (Nat.cast_le (α:=ℤ).mpr count)
    simp only [Peaks.load,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    apply sum_le_sum
    intro t ht
    by_cases hit : Peaks.corner S (cell t) (alt t)=w
    · simp only [term,hit,if_true,abs_mul]
      exact (mul_le_mul (unit t ht) ((peakBox (cell t) (alt t)).abs_sign S) (abs_nonneg _) (by decide)).trans_eq (one_mul _)
    · simp [term,hit]
  apply (sum_le_sum per).trans
  rw [sum_const,nsmul_eq_mul,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast rest.card_le_univ.trans_eq Fintype.card_finset) (Nat.cast_nonneg B)

theorem Box.zero_fiber [Nonempty V] (b : Box A V) (I : Finset A) (miss : ¬b.delta⊆I) (u : I→V) :
    (∑ x∈univ.filter (fun x : A→V => (fun i : I => x i)=u),b.value x)=0 := by
  let w (i : A) := if h : i∈I then u ⟨i,h⟩ else Classical.choice inferInstance
  have same (x : Cell) : ((fun i : I => x i)=u) ↔ Peaks.agrees I x w := by
    constructor
    · intro eq i hi
      simpa [w,hi] using congrFun eq ⟨i,hi⟩
    · intro h
      funext i
      simpa [w,i.property] using h i.val i.property
  simp_rw [same]
  rw [b.partial_sum,b.projection_zero miss]

theorem zero_remainder [Nonempty V] (earlier : Finset (Finset A)) (x : Cell→ℤ)
    (zero : Tensor.ZeroProjections earlier x) (T : Finset K) (shapes : K→Box A V) (z : K→ℤ)
    (admissible : ∀ t∈T,Tensor.Admissible earlier (shapes t).delta) :
    Tensor.ZeroProjections earlier (fun w => x w-∑ t∈T,z t*(shapes t).value w) := by
  intro I hi u
  rw [sum_sub_distrib,zero I hi u,sum_comm]
  simp only [←mul_sum]
  simp only [zero_sub,neg_eq_zero]
  apply sum_eq_zero
  intro t ht
  rw [(shapes t).zero_fiber I (admissible t ht I hi) u,mul_zero]

end DesignThresholds.PartiteList
