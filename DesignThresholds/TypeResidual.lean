module

public import DesignThresholds.TypeProjection
public import DesignThresholds.CapacityUnits

@[expose] public section

/-! Previously solved face types force actual zero projections of every
subsequent residual. The coordinate fibers are tested on the full overlap,
including when the overlap is empty. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset PartiteBox
open scoped Classical
variable {ι V : Type*} [Fintype ι] [Fintype V] [Nonempty V]

def previous (I : Finset ι) (done : Finset (Finset ι)) := done.image (inside I)

omit [Fintype ι] in
theorem previous_proper {I : Finset ι} {done : Finset (Finset ι)} (unseen : I∉done)
    (ranks : ∀ J∈done,I.card=J.card) : Tensor.Admissible (previous I done) univ := by
  intro K hK
  obtain ⟨J,hJ,rfl⟩ := mem_image.mp hK
  exact inside_proper (ranks J hJ) (fun eq => unseen (eq ▸ hJ))

theorem residual_zero {r : ℕ} {I : Finset ι} {done : Finset (Finset ι)}
    (rank : I.card=r) (ranks : ∀ J∈done,J.card=r) (x : Rows ι V ℤ) (compatible : Compatible r x)
    (solved : ∀ J∈done,∀ u,x J u=0) : Tensor.ZeroProjections (previous I done) (x I) := by
  intro K hK u
  obtain ⟨J,hJ,rfl⟩ := mem_image.mp hK
  let v := full (inside I J) u
  let w := full I v
  have eq (i : inside I J) : w i.val.val=u i :=
    (full_eq I v i.val).trans (full_eq (inside I J) u i)
  have same (s : I→V) : ((fun i : inside I J => s i)=u) ↔ Peaks.agrees (inside I J) s (fun i => w i) := by
    constructor
    · intro yes i hi
      exact (congrFun yes ⟨i,hi⟩).trans (eq ⟨i,hi⟩).symm
    · intro yes;funext i;exact (yes i.val i.property).trans (eq i)
  trans ∑ v∈univ.filter (fun v : I→V => Peaks.agrees (inside I J) v (fun i => w i)),x I v
  · apply sum_congr _ (fun _ _ => rfl)
    ext v;simp [same]
  rw [fiber_inside I J (x I) w]
  rw [compatible I J rank (ranks J hJ) (I∩J) inter_subset_left inter_subset_right]
  simp [marginal,solved J hJ]

omit [Nonempty V] in
theorem line_increase (C : (ι→V)→ℕ) {B : ℕ} (line : lineBound C B) (pad : ℕ) :
    lineBound (fun w => C w+pad) (B+pad) := by
  intro i w
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,add_mul]
  apply Nat.add_le_add (line i w)
  have cnt := Peaks.fiber_size ({i}ᶜ) w
  rw [card_compl,card_singleton] at cnt
  have ne : 0<Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have one : Fintype.card ι-(Fintype.card ι-1)=1 := by omega
  rw [one,pow_one] at cnt
  rw [cnt,Nat.mul_comm];rfl

end DesignThresholds.PartiteList
