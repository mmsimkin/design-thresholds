module

public import DesignThresholds.PeakPlacement
public import DesignThresholds.FillingList
public import DesignThresholds.TensorSpan

@[expose] public section

/-! Signed corners of a difference box, including degenerate edges and
singleton coordinates. The same corner enumeration records the unsigned
load and all projections of the signed box. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset PartiteBox
open scoped Classical
variable {A V E : Type*} [Fintype A]

structure Box (A V : Type*) where
  plus : A→V
  minus : A→V
  delta : Finset A

def Box.vertex (b : Box A V) (S : Finset A) := Peaks.corner S b.plus b.minus

def Box.negSign (b : Box A V) (i : A) : ℤ := if i∈b.delta then -1 else 0

def Box.sign (b : Box A V) (S : Finset A) : ℤ := ∏ i∈S,b.negSign i

omit [Fintype A] in
theorem Box.abs_sign (b : Box A V) (S : Finset A) : |b.sign S|≤1 := by
  by_cases sub : S⊆b.delta
  · have eq : b.sign S=(-1)^S.card := by
      unfold sign
      rw [←prod_const]
      exact prod_congr rfl (fun i hi => ite_eq_left (sub hi))
    simp [eq]
  · obtain ⟨i,hi,out⟩ := Finset.not_subset.mp sub
    have eq : b.sign S=0 := prod_eq_zero hi (by simp [negSign,out])
    simp [eq]

def hit (K : Finset A) (i : A) (x w : V) : ℤ := if i∉K ∨ x=w then 1 else 0

/-- Projection of the signed box on K. Only one tuple of complementary
labels will be used when the box is extended to the other parts. -/
theorem Box.project (b : Box A V) (K : Finset A) (w : A→V) :
    (∑ S : Finset A,if Peaks.agrees K (b.vertex S) w then b.sign S else 0)=
      ∏ i,(b.negSign i*hit K i (b.minus i) (w i)+hit K i (b.plus i) (w i)) := by
  rw [Fintype.prod_add]
  apply sum_congr rfl
  intro S _
  have test : ∏ i,hit K i (b.vertex S i) (w i)=if Peaks.agrees K (b.vertex S) w then 1 else 0 := by
    simp only [hit,Fintype.prod_ite_zero,prod_const_one]
    congr 1
    ext
    simp [Peaks.agrees,or_iff_not_imp_left]
  rw [←show b.sign S*(if Peaks.agrees K (b.vertex S) w then 1 else 0)=(if Peaks.agrees K (b.vertex S) w then b.sign S else 0) from by simp [mul_ite],←test]
  rw [prod_mul_distrib]
  unfold sign
  rw [mul_assoc]
  congr 1
  rw [←prod_mul_prod_compl S (fun i => hit K i (b.vertex S i) (w i))]
  congr 1
  · apply prod_congr rfl;intro i hi;simp [vertex,Peaks.corner,hi]
  · apply prod_congr rfl;intro i hi;simp [vertex,Peaks.corner,mem_compl.mp hi]

theorem Box.projection_zero (b : Box A V) {K : Finset A} (miss : ¬b.delta⊆K) (w : A→V) :
    (∑ S : Finset A,if Peaks.agrees K (b.vertex S) w then b.sign S else 0)=0 := by
  obtain ⟨i,hi,out⟩ := Finset.not_subset.mp miss
  rw [b.project]
  exact prod_eq_zero (mem_univ i) (by simp [negSign,hit,hi,out])

def columnBox (ends : E→V×V) (c : A→E⊕V) : Box A V where
  plus := fun i => (c i).elim (fun e => (ends e).2) id
  minus := fun i => (c i).elim (fun e => (ends e).1) id
  delta := Tensor.axes c

theorem column_projection (ends : E→V×V) (earlier : Finset (Finset A)) (c : Tensor.Column V E earlier) (w : A→V) :
    (∑ S : Finset A,if (columnBox ends c.val).vertex S=w then (columnBox ends c.val).sign S else 0)=
      Tensor.matrix ends earlier w c := by
  have same (u : A→V) : Peaks.agrees univ u w ↔ u=w := by simp [Peaks.agrees,funext_iff]
  simp_rw [←same]
  rw [Box.project]
  apply prod_congr rfl
  intro i _
  cases hc : c.val i with
  | inl e => simp [columnBox,Tensor.axes,hc,Box.negSign,hit,Tensor.entry];split_ifs <;> norm_num
  | inr v => simp [columnBox,Tensor.axes,hc,Box.negSign,hit,Tensor.entry]

end DesignThresholds.PartiteList
