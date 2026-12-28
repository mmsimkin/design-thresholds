module

public import DesignThresholds.TypeShapes
public import DesignThresholds.TypeProjection
public import DesignThresholds.BoxExtension

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Place all complementary coordinates of a type's stock once. The signed
projection on the current type is unchanged and earlier types see zero. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset PartiteBox
open scoped Classical
variable {ι V : Type} [Fintype ι] [Fintype V] {I : Finset ι} (L : Stock I V)
variable (exts : L.Tag→(Iᶜ : Finset ι)→V)

def block (t : L.Tag) (S : Finset I) := paste I ((L.shape t).vertex S) (exts t)

def place {R : Type*} [AddCommMonoid R] (a : L.Tag→Finset I→R) (w : ι→V) :=
  ∑ t,∑ S,if block L exts t S=w then a t S else 0

def unsigned := place L exts (fun _ _ => (1:ℕ))

def signed (z : L.Tag→ℤ) := place L exts (fun t S => z t*(L.shape t).sign S)

theorem project_place {R : Type*} [AddCommMonoid R] (a : L.Tag→Finset I→R) (J : Finset ι) (w : ι→V) :
    project J (place L exts a) (fun i => w i)=∑ t,∑ S,if
      Peaks.agrees (inside I J) ((L.shape t).vertex S) (fun i => w i) ∧
      Peaks.agrees (inside Iᶜ J) (exts t) (fun i => w i) then a t S else 0 := by
  unfold project place
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  simp only [sum_ite_eq,mem_filter,mem_univ,true_and,agrees_iff,block,paste_agrees]

omit [Fintype V] in
theorem signed_bound (z : L.Tag→ℤ) (unit : ∀ t,|z t|≤1) (w : ι→V) :
    |signed L exts z w|≤unsigned L exts w := by
  unfold signed unsigned place
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum;intro t _
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum;intro S _
  by_cases hit : block L exts t S=w
  · simp only [hit,if_true,abs_mul]
    exact (mul_le_mul (unit t) ((L.shape t).abs_sign _) (abs_nonneg _) (by decide)).trans_eq (one_mul _)
  · simp [hit]

theorem same_type [Nonempty V] (z : L.Tag→ℤ) (u : I→V) :
    project I (signed L exts z) u=∑ t,z t*(L.shape t).value u := by
  let w := full I u
  have eq : (fun i : I => w i)=u := funext (full_eq I u)
  rw [←eq, signed,project_place]
  apply sum_congr rfl
  intro t _
  rw [Box.value,mul_sum]
  apply sum_congr rfl
  intro S _
  have a (v : I→V) : Peaks.agrees (inside I I) v u ↔ v=u := by
    constructor
    · intro h;funext i;exact h i (by simp [inside])
    · intro h i _;exact congrFun h i
  have b : Peaks.agrees (inside Iᶜ I) (exts t) (fun i => w i) := by
    intro i hi;exact ((mem_compl.mp i.property) (mem_filter.mp hi).2).elim
  simp [b,eq,a,mul_ite]

theorem same_type_unsigned [Nonempty V] (u : I→V) :
    project I (unsigned L exts) u=L.load u := by
  let w := full I u
  have eq : (fun i : I => w i)=u := funext (full_eq I u)
  rw [←eq,unsigned,project_place,sum_comm]
  unfold Stock.load
  apply sum_congr rfl;intro S _
  rw [card_filter]
  apply sum_congr rfl;intro t _
  have a (v : I→V) : Peaks.agrees (inside I I) v u ↔ v=u := by
    constructor
    · intro h;funext i;exact h i (by simp [inside])
    · intro h i _;exact congrFun h i
  have b : Peaks.agrees (inside Iᶜ I) (exts t) (fun i => w i) := by
    intro i hi;exact ((mem_compl.mp i.property) (mem_filter.mp hi).2).elim
  simp [b,eq,a]

theorem earlier_type [Nonempty V] (z : L.Tag→ℤ) (J : Finset ι) (miss : ∀ t,¬(L.shape t).delta⊆inside I J)
    (u : J→V) : project J (signed L exts z) u=0 := by
  let w := full J u
  have eq : (fun i : J => w i)=u := funext (full_eq J u)
  rw [←eq,signed,project_place]
  apply sum_eq_zero;intro t _
  by_cases good : Peaks.agrees (inside Iᶜ J) (exts t) (fun i => w i)
  · have h := (L.shape t).projection_zero (miss t) (fun i => w i)
    simp only [good,and_true,←mul_ite_zero,←mul_sum,h,mul_zero]
  · simp [good]

end DesignThresholds.PartiteList
