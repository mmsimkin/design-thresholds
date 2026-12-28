module

public import DesignThresholds.FillingList
public import DesignThresholds.PeakPlacement

@[expose] public section

/-! Capacity units give a fixed index set with independently selectable
signs for every bounded integer target. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset PartiteBox
open scoped Classical
variable {A V : Type*} [Fintype A] [Fintype V]

abbrev UnitIndex {X : Type*} (C : X→ℕ) := (x : X) × Fin (C x)

theorem unit_count {X : Type*} [Fintype X] (C : X→ℕ) (p : X→Prop) :
    (univ.filter (fun t : UnitIndex C => p t.1)).card=∑ u∈univ.filter p,C u := by
  rw [card_filter,Fintype.sum_sigma,sum_filter]
  apply sum_congr rfl
  intro u _
  by_cases hu : p u <;> simp [hu]

theorem unit_signs {X : Type*} [Fintype X] (C : X→ℕ) (x : X→ℤ) (bound : ∀ u,|x u|≤C u) :
    ∃ z : UnitIndex C→ℤ,(∀ t,|z t|≤1) ∧ ∀ u,(∑ t,if t.1=u then z t else 0)=x u := by
  choose s small sum using fun u => signs_of_bound (C u) (x u) (bound u)
  refine ⟨fun t => s t.1 t.2,?_,?_⟩
  · intro t
    rcases (by simpa only [mem_insert,mem_singleton] using small t.1 t.2 : s t.1 t.2= -1 ∨ s t.1 t.2=0 ∨ s t.1 t.2=1)
      with neg | zero | pos <;> simp [*]
  · intro u
    rw [Fintype.sum_sigma]
    have pull (v : X) : (∑ i : Fin (C v),if v=u then s v i else 0) = if v=u then ∑ i,s v i else 0 := by
      by_cases h : v=u <;> simp [h]
    simp [pull,sum]

def lineBound (C : (A→V)→ℕ) (B : ℕ) : Prop :=
  ∀ (i : A) (w : A→V),(∑ u∈univ.filter (fun v => Peaks.agrees ({i}ᶜ) v w),C u)≤B*Fintype.card V

theorem choose_peaks (C : (A→V)→ℕ) (B : ℕ) (size : 2≤Fintype.card V) (line : lineBound C B) :
    ∃ alt : UnitIndex C→A→V,(∀ t,alt t∈Peaks.avoid t.1) ∧ ∀ S : Finset A,S.Nonempty →
      ∀ w,Peaks.load univ (fun t : UnitIndex C => t.1) alt S w≤4^Fintype.card A*B+1 := by
  obtain ⟨alt,h,c⟩ := Peaks.common_alternatives univ (fun t : UnitIndex C => t.1) B size (by
    intro i w
    exact (unit_count C (fun v => Peaks.agrees ({i}ᶜ) v w)).le.trans (line i w))
  exact ⟨alt,fun t => h t (mem_univ _),c⟩

end DesignThresholds.PartiteList
