module

public import DesignThresholds.CapacityUnits

@[expose] public section

/-! Restrict signed list occurrences to any predicate on their underlying
blocks. Positive and negative occurrences are counted separately. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset
open scoped Classical
variable {T W : Type*} [Fintype T] [Fintype W]

omit [Fintype W] in
theorem occurrence_sum (f : T→W) (w : W→ℤ) (z : T→ℤ)
    (eq : ∀ u,(∑ t,if f t=u then z t else 0)=w u) (S : Finset W) :
    (∑ t,if f t∈S then z t else 0)=∑ u∈S,w u := by
  simp_rw [←eq]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  simp

theorem sign_counts (z : T→ℤ) (unit : ∀ t,|z t|≤1) (P M : Finset T)
    (pos : ∀ t,t∈P ↔ z t=1) (neg : ∀ t,t∈M ↔ z t= -1) (inc : T→Prop) [DecidablePred inc] :
    (P.filter inc).card-((M.filter inc).card:ℤ)=∑ t,if inc t then z t else 0 := by
  have split (t : T) : (if inc t then z t else 0)=
      ((if z t=1 ∧ inc t then 1 else 0):ℤ)-(if z t= -1 ∧ inc t then 1 else 0) := by
    have h := abs_le.mp (unit t)
    have cases : z t=1 ∨ z t= -1 ∨ z t=0 := by omega
    rcases cases with h|h|h <;> by_cases hi : inc t <;> simp [h,hi]
  have tally (S : Finset T) (k : ℤ) (sign : ∀ t,t∈S ↔ z t=k) :
      ((S.filter inc).card:ℤ)=∑ t,if z t=k ∧ inc t then 1 else 0 := by
    have sets : S.filter inc=univ.filter (fun t => z t=k ∧ inc t) := by ext t;simp [sign t]
    rw [sum_boole,sets]
  rw [tally P 1 pos,tally M (-1) neg]
  simp only [split,sum_sub_distrib]

end DesignThresholds.PartiteList
