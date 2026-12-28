module

public import DesignThresholds.PartiteSharing
public import DesignThresholds.FillingList

@[expose] public section
/-! Row degrees for the relabelled link lists, including partial old prescriptions. -/
noncomputable section
namespace DesignThresholds.PartiteList.Sharing
open Finset
open scoped Classical
variable {ι O V : Type*} [Fintype ι] [Fintype O] [Fintype V]

def strip (t : Test ι O V) (i : ι) : Option (O ⊕ V) := match t i with
  | some (.inl u) => some (.inl u)
  | _ => none

omit [Fintype ι] [Fintype O] [Fintype V] in
theorem agrees_iff (t : Test ι O V) (b : ι → O ⊕ V) : agrees t b ↔ fits (strip t) b := by
  apply forall_congr'
  intro i
  rcases h : t i with _ | (u|w) <;> simp [accepts,strip,h]

theorem old_eq (L : (ι → O ⊕ V) → ℕ) (t : Test ι O V) : oldCount L t = raw L (strip t) := by
  simp only [oldCount,raw,agrees_iff]

omit [Fintype O] [Fintype V] in
private theorem in_scope (t : Test ι O V) (i : ι) : i ∈ scope t ↔ (t i).isSome := by
  simp [scope]

omit [Fintype O] in
theorem split_scope (t : Test ι O V) :
    (scope (strip t)).card + (fresh t).card = (scope t).card := by
  have eq : scope (strip t) = scope t \ fresh t := by
    ext i; rcases h : t i with _ | (u|w) <;> simp [in_scope,strip,fresh,h]
  have sub : fresh t ⊆ scope t := by
    intro i hi
    obtain ⟨v,h⟩ := (mem_filter.mp hi).2
    simp [scope,h]
  rw [eq,card_sdiff_add_card_eq_card sub]

def thin (t : Test ι O V) (S : Finset ι) (i : ι) : Option (O ⊕ V) := if i ∈ S then t i else none

omit [Fintype O] [Fintype V] in
theorem scope_thin (t : Test ι O V) (S : Finset ι) (sub : S ⊆ scope t) : scope (thin t S) = S := by
  ext i; by_cases hi : i ∈ S
  · simpa [in_scope,thin,hi] using (mem_filter.mp (sub hi)).2
  · simp [in_scope,thin,hi]

theorem raw_thin (L : (ι → O ⊕ V) → ℕ) (t : Test ι O V) (S : Finset ι) :
    raw L t ≤ raw L (thin t S) := by
  apply sum_le_sum
  intro b _
  split_ifs with h h' h'
  · rfl
  · exfalso; apply h'
    intro i
    by_cases hi : i∈S
    · simpa [thin,hi] using h i
    · simp [thin,hi,accepts]
  all_goals exact Nat.zero_le _

theorem upper_rank (L : (ι → O ⊕ V) → ℕ) (t : Test ι O V) {r : ℕ}
    (large : r ≤ (scope t).card) {H : ℝ} (cap : ∀ s, (scope s).card = r → (raw L s : ℝ) ≤ H) :
    (raw L t : ℝ) ≤ H := by
  obtain ⟨S,sub,size⟩ := exists_subset_card_eq large
  exact (Nat.cast_le.mpr (raw_thin L t S)).trans (cap _ ((congrArg card (scope_thin t S sub)).trans size))

def addTests (t : Test ι O V) (D : Finset ι) (u : D → O ⊕ V) (i : ι) : Option (O ⊕ V) :=
  if h : i∈D then some (u ⟨i,h⟩) else t i

omit [Fintype O] [Fintype V] in
theorem scope_add (t : Test ι O V) (D : Finset ι) (u : D → O ⊕ V) :
    scope (addTests t D u) = D ∪ scope t := by
  ext i; by_cases h : i∈D <;> simp [in_scope,addTests,h]

private theorem add_raw (L : (ι → O ⊕ V) → ℕ) (t : Test ι O V) (D : Finset ι)
    (clean : Disjoint D (scope t)) :
    raw L t = ∑ u : D → O ⊕ V, raw L (addTests t D u) := by
  let key (b : ι → O ⊕ V) (i : D) := b i
  have character (b : ι → O ⊕ V) (u : D → O ⊕ V) :
      fits (addTests t D u) b ↔ key b = u ∧ fits t b := by
    constructor
    · intro h
      refine ⟨funext (fun i => h i (u i) (by simp [addTests,i.property])),fun i => ?_⟩
      by_cases inc : i∈D
      · have none : t i = none := by
          cases hh : t i with
          | none => rfl
          | some y => exact (disjoint_left.mp clean inc (by simp [scope,hh])).elim
        simp [none,accepts]
      · simpa [addTests,inc] using h i
    · rintro ⟨rfl,ok⟩ i
      by_cases inc : i∈D
      · simp [addTests,inc,key,accepts]
      · simpa [addTests,inc] using ok i
  unfold raw
  rw [←sum_fiberwise univ key]
  apply sum_congr rfl
  intro u _
  simp only [sum_filter]
  exact sum_congr rfl fun b _ => by by_cases eq : key b = u <;> simp [character,eq]

/-- Lower-dimensional degree from the same bound on every extension to rank r. -/
theorem lower_rank (L : (ι → O ⊕ V) → ℕ) (t : Test ι O V) {r : ℕ}
    (small : (scope t).card ≤ r) (available : r ≤ Fintype.card ι)
    {A : ℝ} (cap : ∀ s, (scope s).card = r → (raw L s : ℝ) ≤ A) :
    (raw L t : ℝ) ≤ (Fintype.card (O ⊕ V) : ℝ)^(r-(scope t).card) * A := by
  obtain ⟨S,sub,_,sz⟩ := exists_subsuperset_card_eq (subset_univ (scope t)) small
    (by simpa using available : r ≤ (univ : Finset ι).card)
  let D := S \ scope t
  have size : D.card = r-(scope t).card := (card_sdiff_of_subset sub).trans (by rw [sz])
  have clean : Disjoint D (scope t) := sdiff_disjoint
  have su (u : D → O ⊕ V) : (scope (addTests t D u)).card = r := by
    rw [scope_add,sdiff_union_of_subset sub,sz]
  rw [add_raw L t D clean,Nat.cast_sum]
  refine (sum_le_sum (fun u (_ : u∈univ) => cap _ (su u))).trans_eq ?_
  simp [size,nsmul_eq_mul]

/-- Every partial prescription is exactly one of the physical row entries. -/
def assignment (t : Test ι O V) (i : scope t) : O ⊕ V := (t i).get (mem_filter.mp i.property).2

theorem raw_project (L : (ι → O ⊕ V) → ℕ) (t : Test ι O V) :
    raw L t = project (scope t) L (assignment t) := by
  have eq (b : ι → O ⊕ V) : fits t b ↔ (fun i : scope t => b i) = assignment t := by
    constructor
    · intro h; funext i
      apply h i
      exact (Option.some_get ..).symm
    · intro h i w hw
      have hi : i ∈ scope t := by simp [scope,hw]
      have e := congrFun h ⟨i,hi⟩
      simpa [assignment,hw] using e
  simp only [raw,project,sum_filter]
  apply sum_congr rfl
  intro b _
  by_cases h : fits t b
  · simp only [h,(eq b).mp h,ite_true]
  · simp only [h,(eq b).not.mp h,ite_false]

end DesignThresholds.PartiteList.Sharing
