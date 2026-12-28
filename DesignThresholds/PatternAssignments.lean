module

public import DesignThresholds.PatternLoads

@[expose] public section

/-! Counts for injective placements avoiding already assigned root labels.
The alphabets may coincide, overlap, or be distinct part classes. -/
namespace DesignThresholds.Pattern

variable {P V : Type*} [DecidableEq P] [DecidableEq V] [Fintype P]

/-- Allowed assignments before sampling reserve faces. -/
def placements (alphabet : P → Finset V) (old : Finset V) : Finset (P → V) :=
  (Fintype.piFinset alphabet).filter fun f => Function.Injective f ∧ ∀ i, f i ∉ old

omit [DecidableEq V] in
private theorem erase_bound (alphabet : P → Finset V) {n : ℕ}
    (size : ∀ i, (alphabet i).card = n) (i : P) (A : Finset (P → V))
    (inside : A ⊆ Fintype.piFinset alphabet)
    (recover : ∀ f ∈ A, ∀ g ∈ A, (∀ x, x ≠ i → f x = g x) → f i = g i) :
    A.card ≤ n^(Fintype.card P-1) := by
  let T := (Finset.univ : Finset P).erase i
  let key (f : P → V) (j : T) := f j
  have code := Finset.card_le_card_of_injOn (s := A) (t := Fintype.piFinset (fun j : T => alphabet j))
    key (fun f hf => Fintype.mem_piFinset.mpr fun j => Fintype.mem_piFinset.mp (inside hf) j) (by
      intro f hf g hg heq
      have same (j : P) (hj : j ≠ i) : f j = g j :=
        congrFun heq ⟨j,Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩⟩
      funext j
      by_cases h : j = i
      · exact h ▸ recover f hf g hg same
      · exact same j h)
  rw [Fintype.card_piFinset] at code
  simpa [size,T,Finset.card_erase_of_mem] using code

/-- Starting with n choices at each position, the loss to any repeated label
or a hit on an old label is at most (u²+u|old|)n^(u−1), with u positions. -/
theorem placement_count (alphabet : P → Finset V) (old : Finset V) {n : ℕ}
    (size : ∀ i, (alphabet i).card = n) :
    (placements alphabet old).card ≤ n^(Fintype.card P) ∧
      n^(Fintype.card P) ≤ (placements alphabet old).card +
        ((Fintype.card P)^2 + (Fintype.card P)*old.card)*n^(Fintype.card P-1) := by
  classical
  let A := Fintype.piFinset alphabet
  let X : Finset P := Finset.univ
  let pairs (ij : P × P) := A.filter fun f => ij.1 ≠ ij.2 ∧ f ij.1 = f ij.2
  let roots (iv : P × V) := A.filter fun f => f iv.1 = iv.2
  let C := (X ×ˢ X).biUnion pairs
  let O := (X ×ˢ old).biUnion roots
  have Ac : A.card = n^(Fintype.card P) := by simp [A,Fintype.card_piFinset,size]
  have hsub : A ⊆ placements alphabet old ∪ (C ∪ O) := by
    intro f hf
    by_cases hp : f ∈ placements alphabet old
    · exact Finset.mem_union_left _ hp
    · apply Finset.mem_union_right
      by_cases inj : Function.Injective f
      · have ho : ¬ ∀ i, f i ∉ old := fun h => hp (Finset.mem_filter.mpr ⟨hf,inj,h⟩)
        push Not at ho
        obtain ⟨i,hi⟩ := ho
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨(i,f i),Finset.mem_product.mpr ⟨Finset.mem_univ _,hi⟩,Finset.mem_filter.mpr ⟨hf,rfl⟩⟩)
      · unfold Function.Injective at inj
        push Not at inj
        obtain ⟨i,j,eq,ne⟩ := inj
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨(i,j),Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_univ _⟩,Finset.mem_filter.mpr ⟨hf,ne,eq⟩⟩)
  have pb := Finset.card_biUnion_le_card_mul (X ×ˢ X) pairs (n^(Fintype.card P-1)) (by
    rintro ⟨i,j⟩ _
    apply erase_bound alphabet size i _ (Finset.filter_subset ..)
    intro f hf g hg h
    obtain ⟨_,ne,eq⟩ := Finset.mem_filter.mp hf
    exact eq.trans ((h j ne.symm).trans (Finset.mem_filter.mp hg).2.2.symm))
  have ob := Finset.card_biUnion_le_card_mul (X ×ˢ old) roots (n^(Fintype.card P-1)) (by
    rintro ⟨i,v⟩ _
    apply erase_bound alphabet size i _ (Finset.filter_subset ..)
    exact fun f hf g hg _ => (Finset.mem_filter.mp hf).2.trans (Finset.mem_filter.mp hg).2.symm)
  change C.card ≤ _ at pb
  change O.card ≤ _ at ob
  simp only [Finset.card_product,X,Finset.card_univ] at pb ob
  refine ⟨(Finset.card_le_card (Finset.filter_subset ..)).trans_eq Ac, ?_⟩
  rw [← Ac]
  calc
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le ..
    _ ≤ (placements alphabet old).card + (C.card+O.card) := Nat.add_le_add_left (Finset.card_union_le ..) _
    _ ≤ _ := by simpa only [sq,Nat.add_mul] using Nat.add_le_add_left (Nat.add_le_add pb ob) (placements alphabet old).card

end DesignThresholds.Pattern
