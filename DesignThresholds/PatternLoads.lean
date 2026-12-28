module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! Finite positional loads for the named-variable assignments in §7, Lemma 9. -/
namespace DesignThresholds.Pattern

variable {P V : Type*} [DecidableEq P] [DecidableEq V] [Fintype P] [Fintype V]

/-- All the required physical faces for an assignment of labels to positions. -/
def requirements (pattern : Finset (Finset P)) (f : P → V) : Finset (Finset V) :=
  pattern.image fun T => T.image f

omit [DecidableEq P] [Fintype P] [Fintype V] in
theorem card_requirements (pattern : Finset (Finset P)) (f : P → V) (injective : Function.Injective f) :
    (requirements pattern f).card = pattern.card :=
  Finset.card_image_of_injective _ (Finset.image_injective injective)

omit [DecidableEq V] in
/-- Number of functions from p positions to labels with a prescribed alphabet
on a subset. Both alphabets may be empty. -/
theorem assignments_bound (A : Finset (P → V)) (T : Finset P) (e : Finset V)
    (restricted : ∀ f ∈ A, ∀ i ∈ T, f i ∈ e) :
    A.card ≤ e.card^T.card * (Fintype.card V)^(Fintype.card P-T.card) := by
  classical
  let sets (i : P) := if i ∈ T then e else Finset.univ
  have sub : A ⊆ Fintype.piFinset sets := by
    intro f hf
    apply Fintype.mem_piFinset.mpr
    intro i
    by_cases hi : i ∈ T
    · simpa [sets,hi] using restricted f hf i hi
    · simp [sets,hi]
  apply (Finset.card_le_card sub).trans_eq
  rw [Fintype.card_piFinset, ← Finset.prod_sdiff (Finset.subset_univ T)]
  have h₁ : ∏ i ∈ T, (sets i).card = e.card^T.card := by
    rw [Finset.prod_congr rfl (fun i (hi : i ∈ T) => show (sets i).card = e.card by simp [sets,hi]), Finset.prod_const]
  have h₂ : ∏ i ∈ Finset.univ \ T, (sets i).card =
      (Fintype.card V)^(Fintype.card P-T.card) := by
    have eq (i : P) (hi : i ∈ Finset.univ \ T) : (sets i).card = Fintype.card V := by
      simp [sets,(Finset.mem_sdiff.mp hi).2]
    rw [Finset.prod_congr rfl eq, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp
  rw [h₁,h₂,mul_comm]

/-- Changing one physical r-face can affect only the union of the assignment
fibers for its pattern positions. The estimate is uniform over both tests and
their dependence on the reserve. -/
theorem unrooted_load (A : Finset (P → V)) (pattern : Finset (Finset P)) {r : ℕ}
    (rank : ∀ T ∈ pattern, T.card = r) (e : Finset V) (he : e.card = r) :
    (A.filter (fun f => e ∈ requirements pattern f)).card ≤
      pattern.card * (r^r * (Fintype.card V)^(Fintype.card P - r)) := by
  classical
  let hit (T : Finset P) := A.filter (fun f => T.image f = e)
  have sub : A.filter (fun f => e ∈ requirements pattern f) ⊆ pattern.biUnion hit := by
    intro f hf
    obtain ⟨hA,hs⟩ := Finset.mem_filter.mp hf
    obtain ⟨T,hT,eq⟩ := Finset.mem_image.mp hs
    exact Finset.mem_biUnion.mpr ⟨T,hT,Finset.mem_filter.mpr ⟨hA,eq⟩⟩
  apply (Finset.card_le_card sub).trans (Finset.card_biUnion_le_card_mul _ _ _ ?_)
  intro T hT
  have bound := assignments_bound (hit T) T e (by
    intro f hf i hi
    exact (Finset.mem_filter.mp hf).2 ▸ Finset.mem_image_of_mem f hi)
  simpa only [he,rank T hT] using bound

omit [DecidableEq V] [Fintype P] in
/-- Ordered tests on two sets of positions can realize at most this many
pairs of arbitrary families. Their union bound may precede the random sample. -/
theorem test_pairs (T S : Finset P) :
    Fintype.card (Finset (T → V) × Finset (S → V)) =
      2^((Fintype.card V)^T.card+(Fintype.card V)^S.card) := by
  simp [Fintype.card_finset, pow_add]

/-- A rooted pattern records the fixed labels and free positions of each face. -/
def rootedRequirements {I : Type*} (idx : Finset I) (fixed : I → Finset V) (free : I → Finset P)
    (f : P → V) := idx.image (fun i => fixed i ∪ (free i).image f)

/-- A physical face with j labels outside the root prescribes precisely j
free positions for every injective assignment in its fiber. -/
theorem rooted_load {I : Type*} (A : Finset (P → V)) (idx : Finset I) (O : Finset V)
    (fixed : I → Finset V) (free : I → Finset P) (old : ∀ i ∈ idx, fixed i ⊆ O)
    (fresh : ∀ f ∈ A, ∀ p, f p ∉ O) (inj : ∀ f ∈ A, Function.Injective f) (e : Finset V) :
    (A.filter (fun f => e ∈ rootedRequirements idx fixed free f)).card ≤
      idx.card * (e.card^(e \ O).card * (Fintype.card V)^(Fintype.card P - (e \ O).card)) := by
  classical
  let hit (i : I) := A.filter (fun f => fixed i ∪ (free i).image f = e)
  have sub : A.filter (fun f => e ∈ rootedRequirements idx fixed free f) ⊆ idx.biUnion hit := by
    intro f hf
    obtain ⟨hA,hs⟩ := Finset.mem_filter.mp hf
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp hs
    exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨hA,eq⟩⟩
  apply (Finset.card_le_card sub).trans (Finset.card_biUnion_le_card_mul _ _ _ ?_)
  intro i hi
  by_cases empty : (hit i).Nonempty
  · obtain ⟨f,hf⟩ := empty
    obtain ⟨hfA,eq⟩ := Finset.mem_filter.mp hf
    have diff : e \ O = (free i).image f := by
      rw [← eq]
      ext v
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨(h | h),ho⟩
        · exact False.elim (ho (old i hi h))
        · exact h
      · intro h
        refine ⟨Or.inr h, ?_⟩
        obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
        exact fresh f hfA p
    rw [diff, Finset.card_image_of_injective _ (inj f hfA)]
    apply assignments_bound
    intro g hg p hp
    obtain ⟨_,eq'⟩ := Finset.mem_filter.mp hg
    exact eq' ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem g hp)
  · simp [Finset.not_nonempty_iff_eq_empty.mp empty]

/-- A j-outside face is determined by its old part and its j-set of other
labels, yielding the coordinate count used in the rooted squared-load bound. -/
theorem outside_count (Q : Finset (Finset V)) (O : Finset V) (j : ℕ) :
    (Q.filter (fun e => (e \ O).card = j)).card ≤ 2^O.card * (Fintype.card V)^j := by
  classical
  let targets := O.powerset ×ˢ (Finset.univ : Finset V).powersetCard j
  have enc := Finset.card_le_card_of_injOn (s := Q.filter (fun e => (e \ O).card = j))
    (t := targets) (fun e => (e ∩ O, e \ O)) (by
      intro e he
      exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(Finset.mem_filter.mp he).2⟩⟩) (by
      intro e _ f _ h
      have eq₁ := congrArg Prod.fst h
      have eq₂ := congrArg Prod.snd h
      have eq := congrArg₂ (fun (a b : Finset V) => a ∪ b) eq₁ eq₂
      have recover (a : Finset V) : a ∩ O ∪ a \ O = a := by
        ext v
        simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
        tauto
      simpa only [recover] using eq)
  simp only [targets,Finset.card_product,Finset.card_powerset,Finset.card_powersetCard,Finset.card_univ] at enc
  exact enc.trans (Nat.mul_le_mul_left _ (Nat.choose_le_pow ..))

end DesignThresholds.Pattern
