module

public import DesignThresholds.ReserveDamage

@[expose] public section

/-! Coordinate reordering for the physical ridge and hole tests in §7, Lemma 10. -/
noncomputable section
namespace DesignThresholds.Damage

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]

/-- Put all ridge coordinates first and the distinguished outside coordinate last.
The other labels of the hole can be reconstructed from the first two coordinate lists. -/
theorem named_coordinates (S T : Finset P) (a : P) {k u : ℕ} (hS : S.card = k)
    (hP : Fintype.card P = k+u+1) (has : a ∉ S) :
    ∃ (coords : (P → V) → (Fin k → V) × (Fin u → V) × V)
      (rest : (Fin k → V) → (Fin u → V) → Finset V), Function.Injective coords ∧
        ∀ w, Finset.univ.image (coords w).1 = S.image w ∧ (coords w).2.2 = w a ∧
          rest (coords w).1 (coords w).2.1 = (T.erase a).image w := by
  classical
  let M := (Finset.univ \ S).erase a
  have hm (i : P) : i ∈ M ↔ i ≠ a ∧ i ∉ S := by simp [M]
  have sz : M.card = u := by
    have ha : a ∈ Finset.univ \ S := by simp [has]
    simp only [M, Finset.card_erase_of_mem ha, Finset.card_sdiff_of_subset (Finset.subset_univ S),
      Finset.card_univ, hP, hS]
    omega
  let left : Fin k ≃ S := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans hS)).symm
  let mid : Fin u ≃ M := (Fintype.equivFinOfCardEq ((Fintype.card_coe M).trans sz)).symm
  let coords (w : P → V) := (fun i => w (left i), fun i => w (mid i), w a)
  let fromLeft := Finset.univ.filter (fun i => (left i : P) ∈ T)
  let fromMid := Finset.univ.filter (fun i => (mid i : P) ∈ T)
  let rest (x : Fin k → V) (y : Fin u → V) := fromLeft.image x ∪ fromMid.image y
  refine ⟨coords, rest, ?_, ?_⟩
  · intro w w' heq
    funext i
    by_cases h : i ∈ S
    · have eq := congrFun (congrArg Prod.fst heq) (left.symm ⟨i,h⟩)
      simpa [coords] using eq
    by_cases hi : i = a
    · subst i
      exact congrArg (fun z => z.2.2) heq
    have hi' : i ∈ M := (hm i).mpr ⟨hi,h⟩
    have eq := congrFun (congrArg (fun z => z.2.1) heq) (mid.symm ⟨i,hi'⟩)
    simpa [coords] using eq
  · intro w
    refine ⟨?_,rfl,?_⟩
    · ext v
      constructor
      · intro hv
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
        exact Finset.mem_image.mpr ⟨left i,(left i).prop,rfl⟩
      · intro hv
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
        refine Finset.mem_image.mpr ⟨left.symm ⟨i,hi⟩,Finset.mem_univ _,?_⟩
        simp [coords]
    · ext v
      constructor
      · intro hv
        rcases Finset.mem_union.mp hv with hl | hr
        · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hl
          have ne : (left i : P) ≠ a := fun eq => has (eq ▸ (left i).prop)
          exact Finset.mem_image.mpr ⟨left i,Finset.mem_erase.mpr ⟨ne,(Finset.mem_filter.mp hi).2⟩,rfl⟩
        · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
          have ne := ((hm _).mp (mid i).prop).1
          exact Finset.mem_image.mpr ⟨mid i,Finset.mem_erase.mpr ⟨ne,(Finset.mem_filter.mp hi).2⟩,rfl⟩
      · intro hv
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨hne,hit⟩ := Finset.mem_erase.mp hi
        by_cases his : i ∈ S
        · apply Finset.mem_union_left
          refine Finset.mem_image.mpr ⟨left.symm ⟨i,his⟩,?_,?_⟩
          · simpa [fromLeft] using hit
          · simp [coords]
        · have him := (hm i).mpr ⟨hne,his⟩
          apply Finset.mem_union_right
          refine Finset.mem_image.mpr ⟨mid.symm ⟨i,him⟩,?_,?_⟩
          · simpa [fromMid] using hit
          · simp [coords]

open Pattern

variable {I E : Type*} [Fintype V] [DecidableEq E]

/-- Physical positional form of the damage inequality. The hole degree is measured at
the actual image of the hole positions with the last position erased. -/
theorem finite_damage_named (A : Finset (P → V)) (pattern : Finset (Finset P))
    (H : Finset (Finset V)) {k u : ℕ} {p n κ η ambient error : ℝ}
    (good : ¬ ∃ S : Finset P, S.card < k+1 ∧ ∃ T : Finset P, T.card < k+1 ∧
      twoTestFailure A pattern S T p error H)
    (L : Finset (Finset V)) (bad : Finset V → Finset E)
    (pairs : Finset (Finset V × (P → V))) (root : (P → V) → E) (positions : Finset I)
    (S T : I → Finset P) (last : I → P) (holes : I → Finset (Finset V))
    (hp : 0 ≤ p) (hn : 0 ≤ n) (hκ : 0 ≤ κ) (hV : (Fintype.card V:ℝ) ≤ ambient*n)
    (rank : ∀ R ∈ L, R.card = k) (hP : Fintype.card P = k+u+1)
    (geometry : ∀ t ∈ positions, (S t).card = k ∧ (T t).card ≤ k ∧ last t ∈ T t ∧ last t ∉ S t)
    (placements : ∀ w ∈ A, Function.Injective w)
    (manyRoots : ∀ R ∈ L, η*n ≤ ((bad R).card:ℝ))
    (manyLosses : ∀ R ∈ L, ∀ e ∈ bad R, p^pattern.card*n^u/4 ≤
      ((pairs.filter (fun x => x.1 = R ∧ root x.2 = e)).card:ℝ))
    (witness : ∀ x ∈ pairs, x.2 ∈ A ∧ requirements pattern x.2 ⊆ H ∧
      ∃ t ∈ positions, x.1 = (S t).image x.2 ∧ x.1 ∈ L ∧ (T t).image x.2 ∈ holes t)
    (holeDegree : ∀ t ∈ positions, ∀ w ∈ ridgeHoleWords A (S t) (T t) L (holes t),
      ((holes t).filter (((T t).erase (last t)).image w ⊆ ·)).card ≤ (2*κ*n : ℝ)) :
    (η/4 - 2*κ*positions.card*(k:ℝ)^k*ambient^u) * p^pattern.card * n^(u+1) * L.card ≤
      positions.card*error := by
  classical
  choose coords rest inj recover using fun t : ↥positions =>
    named_coordinates (V := V) (S t) (T t) (last t) (geometry t t.prop).1 hP (geometry t t.prop).2.2.2
  let reorder (t : I) (w : P → V) :=
    if ht : t ∈ positions then coords ⟨t,ht⟩ w else (fun _ => w (last t),fun _ => w (last t),w (last t))
  let partialHole (t : I) (x : Fin k → V) (y : Fin u → V) :=
    if ht : t ∈ positions then rest ⟨t,ht⟩ x y else ∅
  apply finite_damage_on_reserve A pattern H good L bad pairs root positions S T holes reorder partialHole
    hp hn hκ hV rank (fun t ht => ⟨(geometry t ht).1.le,(geometry t ht).2.1⟩) manyRoots manyLosses witness
  · intro t ht
    simpa only [reorder,dite_eq_left ht] using (inj ⟨t,ht⟩).injOn (s := ridgeHoleWords A (S t) (T t) L (holes t))
  · intro t ht w hw
    obtain ⟨ridge,lastEq,restEq⟩ := recover ⟨t,ht⟩ w
    simp only [reorder,partialHole,dite_eq_left ht,lastEq,restEq]
    refine ⟨ridge,?_,?_⟩
    · intro mem
      obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp mem
      exact (Finset.mem_erase.mp hi).1 (placements w (Finset.mem_filter.mp hw).1 eq)
    · rw [← Finset.image_insert,Finset.insert_erase (geometry t ht).2.2.1]
  · intro t ht w hw
    simpa only [reorder,partialHole,dite_eq_left ht,(recover ⟨t,ht⟩ w).2.2] using holeDegree t ht w hw

end DesignThresholds.Damage
