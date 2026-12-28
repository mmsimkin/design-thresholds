module

public import DesignThresholds.PartiteListPush

@[expose] public section

/-! Padding with unused labels and independently embedding the private alphabets
of a link preserve a filling list and its degree bounds. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset
open scoped Classical
variable {ι V W R : Type*} [Fintype ι] [Fintype V] [Fintype W]

theorem fiber_image {A B : Type*} [Fintype A] [DecidableEq B] [AddCommMonoid R]
    (f : A → B) (inj : Function.Injective f) (z : A → R) (u : A) :
    fiberSum f z (f u) = z u := by
  simp [fiberSum,sum_filter,inj.eq_iff]

theorem fiber_miss {A B : Type*} [Fintype A] [DecidableEq B] [AddCommMonoid R]
    (f : A → B) (z : A → R) (u : B) (miss : u ∉ Set.range f) : fiberSum f z u = 0 := by
  apply sum_eq_zero
  intro a ha
  exact (miss ⟨a,(mem_filter.mp ha).2⟩).elim

omit [Fintype ι] [Fintype V] [Fintype W] in
theorem tuple_injective (f : ∀ _ : ι, V ↪ W) (S : Finset ι) :
    Function.Injective (mapTuple (fun i => (f i : V → W)) S) := by
  intro u v eq
  exact funext fun j => (f j).injective (congrFun eq j)

theorem embed_degree [AddCommMonoid R] (f : ∀ _ : ι, V ↪ W) (L : (ι → V) → R)
    (S : Finset ι) (u : S → V) :
    project S (pushBlocks (fun i => (f i : V → W)) L) (mapTuple (fun i => (f i : V → W)) S u)
      = project S L u := by
  rw [project_push]
  exact fiber_image _ (tuple_injective f S) _ _

/-- Impossibility of an embedded prescription gives exactly zero load. -/
theorem embed_miss [AddCommMonoid R] (f : ι → V → W) (L : (ι → V) → R)
    (S : Finset ι) (u : S → W) (outside : u ∉ Set.range (mapTuple f S)) :
    project S (pushBlocks f L) u = 0 := by
  rw [project_push]
  exact fiber_miss _ _ _ outside

/-- A filling list remains universal after embedding all alphabets. The
capacity vanishes outside the embedded labels, so every ambient demand lifts. -/
theorem embed_fills (f : ∀ _ : ι, V ↪ W) {r : ℕ} (C : Rows ι V ℕ) (L : (ι → V) → ℕ)
    (fills : Fills r C L) :
    Fills r (pushRows (fun i => (f i : V → W)) C) (pushBlocks (fun i => (f i : V → W)) L) := by
  intro x balanced cap
  let F (i : ι) : V → W := f i
  let y : Rows ι V ℤ := fun S v => x S (mapTuple F S v)
  have reconstruct (S : Finset ι) (hs : S.card = r) : pushRows F y S = x S := by
    funext u
    by_cases present : u ∈ Set.range (mapTuple F S)
    · obtain ⟨u,rfl⟩ := present
      exact fiber_image _ (tuple_injective f S) _ _
    · have xx := cap S hs u
      have empty : pushRows F C S u = 0 := fiber_miss _ _ _ present
      change |x S u| ≤ (pushRows F C S u : ℕ) at xx
      rw [empty,Nat.cast_zero,abs_nonpos_iff] at xx
      exact (fiber_miss _ _ _ present).trans xx.symm
  have ybal : Compatible r y := by
    intro S T ss tt A asub atsub v
    have h := balanced S T ss tt A asub atsub (mapTuple F A v)
    rw [←reconstruct S ss,←reconstruct T tt,marginal_push,marginal_push] at h
    have inj : Function.Injective (mapTuple F A) := tuple_injective f A
    rwa [fiber_image _ inj,fiber_image _ inj] at h
  have ycap (I : Finset ι) (sz : I.card=r) (v : I → V) : |y I v| ≤ C I v := by
    have h := cap I sz (mapTuple F I v)
    change |y I v| ≤ ((fiberSum (mapTuple F I) (C I) (mapTuple F I v) : ℕ):ℤ) at h
    have inj : Function.Injective (mapTuple F I) := tuple_injective f I
    rwa [fiber_image _ inj] at h
  obtain ⟨z,zbound,zrows⟩ := fills y ybal ycap
  refine ⟨pushBlocks F z,fun v => ?_,fun I sz u => ?_⟩
  · unfold pushBlocks fiberSum
    rw [Nat.cast_sum]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun w _ => zbound w)
  · rw [project_push,←reconstruct I sz]
    exact congrArg (fun g => fiberSum (mapTuple F I) g u) (funext (zrows I sz))

end DesignThresholds.PartiteList
