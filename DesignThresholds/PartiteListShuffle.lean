module

public import DesignThresholds.PartiteLinkPool
public import DesignThresholds.PartiteStage

@[expose] public section

/-! Interpreting the common-pool experiment as actual embedded filling lists. -/

noncomputable section
namespace DesignThresholds.PartiteList.Sharing
open Finset
open scoped Classical
variable {ι O V : Type*} [Fintype ι] [Fintype O] [Fintype V]

def testOf (S : Finset ι) (u : S → O ⊕ V) (i : ι) : Option (O ⊕ V) :=
  if h : i∈S then some (u ⟨i,h⟩) else none

omit [Fintype ι] [Fintype O] [Fintype V] in
theorem test_iff (S : Finset ι) (u : S → O ⊕ V) (v : ι → O ⊕ V) :
    fits (testOf S u) v ↔ (fun i : S => v i) = u := by
  constructor
  · intro h
    exact funext fun i => h i (u i) (by simp [testOf,i.property])
  · rintro h i
    by_cases hi : i ∈ S
    · have eq := congrFun h ⟨i,hi⟩
      simp [testOf,hi,accepts,eq]
    · simp [testOf,hi,accepts]

omit [Fintype V] [Fintype O] in
theorem scope_test (S : Finset ι) (u : S → O ⊕ V) : scope (testOf S u)=S := by
  ext i; by_cases h : i∈S <;> simp [scope,testOf,h]

def shuffleEmb (s : Draw ι V) (i : ι) : (O ⊕ V) ↪ (O ⊕ V) :=
  (Equiv.sumCongr (Equiv.refl O) (s i)).toEmbedding

def shuffle (L : (ι → O ⊕ V) → ℕ) (s : Draw ι V) : (ι → O ⊕ V) → ℕ :=
  pushBlocks (fun i => (shuffleEmb s i : O ⊕ V → O ⊕ V)) L

theorem project_shuffle (L : (ι → O ⊕ V) → ℕ) (s : Draw ι V) (S : Finset ι) (u : S → O ⊕ V) :
    project S (shuffle L s) u = load L s (testOf S u) := by
  let F (v : ι → O ⊕ V) (i : ι) := shuffleEmb s i (v i)
  let res (v : ι → O ⊕ V) (j : S) := v j.val
  have first : project S (shuffle L s) u = fiberSum res (fiberSum F L) u := by
    apply sum_congr (filter_congr_decidable ..)
    intro b _
    unfold shuffle pushBlocks fiberSum
    exact sum_congr (filter_congr_decidable ..) (fun _ _ => rfl)
  rw [first,fiber_comp]
  simp only [fiberSum,sum_filter,load]
  apply sum_congr rfl
  intro y _
  have eq := test_iff S u (relabel s y)
  by_cases h : fits (testOf S u) (relabel s y)
  · exact (ite_eq_left (eq.mp h)).trans (ite_eq_left h).symm
  · exact (ite_eq_right (eq.not.mp h)).trans (ite_eq_right h).symm

theorem fills_shuffle {r : ℕ} (C : Rows ι O ℕ) (L : (ι → O ⊕ V) → ℕ)
    (h : Fills r (pushRows (fun _ => Sum.inl) C) L) (s : Draw ι V) :
    Fills r (pushRows (fun _ => Sum.inl) C) (shuffle L s) := by
  have f := embed_fills (fun i => shuffleEmb s i) _ _ h
  rw [push_comp] at f
  exact f

omit [Fintype O] in
theorem fresh_current (S : Finset ι) (u : S → O) :
    fresh (testOf S (fun i => (Sum.inl (u i) : O ⊕ V))) = ∅ := by
  ext i;simp [fresh,testOf]

/-- Tests consisting wholly of current labels have exactly their original
load on every shuffle. -/
theorem fixed_load (L : (ι → O ⊕ V) → ℕ) (s : Draw ι V) {t : Test ι O V} (h : fresh t = ∅) :
    load L s t = oldCount L t := by
  unfold load oldCount
  apply sum_congr rfl
  intro b _
  have eq : fits t (relabel s b) ↔ agrees t b := by
    apply forall_congr'
    intro i
    rcases ht : t i with _ | (o|w)
    · simp [accepts]
    · cases hv : b i <;> simp [accepts,relabel,hv]
    · have inc : i∈fresh t := mem_filter.mpr ⟨mem_univ _,w,ht⟩
      exact (notMem_empty i (h ▸ inc)).elim
  by_cases yes : agrees t b
  · rw [ite_eq_left yes,ite_eq_left (eq.mpr yes)]
  · rw [ite_eq_right yes,ite_eq_right (eq.not.mpr yes)]

theorem current_count (L : (ι → O ⊕ V) → ℕ) (S : Finset ι) (u : S → O) :
    oldCount L (testOf S (fun j => (Sum.inl (u j):O⊕V))) = project S L (fun j => .inl (u j)) := by
  let s : Draw ι V := fun _ => Equiv.refl _
  rw [←fixed_load L s (fresh_current S u), ←project_shuffle]
  have eq : shuffle L s=L := by
    funext v
    have same : (fun (z : ι → O ⊕ V) i => shuffleEmb s i (z i)) = id := by
      funext z i; cases h : z i <;> simp [shuffleEmb,s,h]
    unfold shuffle pushBlocks
    rw [same]
    letI : DecidableEq (O ⊕ V) := Classical.decEq _
    exact fiber_image id Function.injective_id L v
  rw [eq]

end DesignThresholds.PartiteList.Sharing

noncomputable section
namespace DesignThresholds.PartiteList.Sharing
open Finset
open scoped Classical
variable {ι O V : Type*} [Fintype ι] [Fintype O] [Fintype V]

omit [Fintype O] [Fintype V] in
theorem test_assignment (t : Test ι O V) : testOf (scope t) (assignment t) = t := by
  funext i; rcases h : t i with _ | v <;> simp [testOf,assignment,scope,h]

omit [Fintype O] [Fintype V] in
theorem strip_as_old (t : Test ι O V) : ∃ u : scope (strip t) → O,
    strip t = testOf (scope (strip t)) (fun j => .inl (u j)) := by
  have old (j : scope (strip t)) : ∃ u, assignment (strip t) j = .inl u := by
    rcases h : t j with _ | (x|y)
    · have := (mem_filter.mp j.property).2
      simp [strip,h] at this
    · exact ⟨x,by simp [assignment,strip,h]⟩
    · have := (mem_filter.mp j.property).2
      simp [strip,h] at this
  choose u hu using old
  exact ⟨u,(test_assignment _).symm.trans (congrArg (testOf _) (funext hu))⟩

theorem old_as_project (L : (ι → O ⊕ V) → ℕ) (t : Test ι O V) :
    ∃ u : scope (strip t) → O, oldCount L t = project (scope (strip t)) L (fun j => .inl (u j)) := by
  obtain ⟨u,eq⟩ := strip_as_old t
  refine ⟨u,?_⟩
  rw [old_eq,raw_project]
  congr 1
  funext j
  have h := congrFun eq j.val
  have hh : (strip t) j = some (Sum.inl (u j)) := by simpa [testOf,j.property] using h
  exact (Option.some.inj ((Option.some_get ..).trans hh))

/-- All links use the same current prescription when evaluating old masses. -/
theorem old_total {I : Type*} [Fintype I] (L : I → (ι → O ⊕ V) → ℕ) (t : Test ι O V) :
    ∃ u : scope (strip t) → O, (∑ i, oldCount (L i) t) =
      ∑ i, project (scope (strip t)) (L i) (fun j => .inl (u j)) := by
  obtain ⟨u,eq⟩ := strip_as_old t
  refine ⟨u,sum_congr rfl fun i _ => ?_⟩
  rw [old_eq,raw_project]
  congr 1
  funext j
  have h := congrFun eq j.val
  have hh : (strip t) j = some (Sum.inl (u j)) := by simpa [testOf,j.property] using h
  exact Option.some.inj ((Option.some_get ..).trans hh)

end DesignThresholds.PartiteList.Sharing
