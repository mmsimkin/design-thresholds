module

public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Finite load accounting for the replacement argument of §4. -/
noncomputable section
namespace DesignThresholds.Replacement

variable {V E U J : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq U]

/-- E labels individual face occurrences. The physical face and its old part are
fixed at that occurrence's placement. U labels versions of lower support records
or fixed abstract sources. J addresses the possible children of a current source,
counting multiplicity. A reissue can have a new E label. -/
structure IncidenceMap (E U J V : Type*) where
  face : E → Finset V
  oldPart : E → Finset V
  parent : E → U
  dependencies : E → Finset U
  parent_mem : ∀ e, parent e ∈ dependencies e
  address : E → J
  parentFace : U → Finset V
  old_in_face : ∀ e, oldPart e ⊆ face e
  old_in_parent : ∀ e, oldPart e ⊆ parentFace (parent e)

/-- All labelled incidences at the specified physical set S. -/
def through {F : Type*} (face : F → Finset V) (W : Finset F) (S : Finset V) :=
  W.filter (fun e => S ⊆ face e)

variable (D : IncidenceMap E U J V)

def oldOnly (W : Finset E) (S : Finset V) := (through D.face W S).filter (S ⊆ D.oldPart ·)

def usingVariable (W : Finset E) (S : Finset V) := (through D.face W S).filter (¬ S ⊆ D.oldPart ·)

omit [DecidableEq E] [DecidableEq U] in
theorem split_load (W : Finset E) (S : Finset V) :
    (oldOnly D W S).card + (usingVariable D W S).card = (through D.face W S).card :=
  Finset.card_filter_add_card_filter_not ..

/-- Remove explicitly discarded occurrences and every occurrence depending on
any discarded version, before testing any new incidence. -/
def retained (W discarded : Finset E) (dropped : Finset U) :=
  (W \ discarded).filter fun e => Disjoint (D.dependencies e) dropped

omit [DecidableEq V] in
private theorem retained_subset (W discarded : Finset E) (dropped : Finset U) :
    retained D W discarded dropped ⊆ W := (Finset.filter_subset ..).trans Finset.sdiff_subset

/-- A finite prefix of checked placements and deletions. Adding a parent version
back does not restore its old dependents. Each placement tests the total residual load. -/
inductive Prefix (queries : Set (Finset V)) (threshold : Finset V → ℝ) (width : ℕ) :
    Finset U → Finset E → Prop where
  | start (parents : Finset U) : Prefix queries threshold width parents ∅
  | replace {parents : Finset U} {W : Finset E} (before : Prefix queries threshold width parents W)
      (dropped newParents : Finset U) (discarded added : Finset E)
      (available : ∀ e ∈ added, D.dependencies e ⊆ (parents \ dropped) ∪ newParents)
      (addresses : ∀ e ∈ added, ∀ f ∈ retained D W discarded dropped ∪ added,
        (D.parent e,D.address e) = (D.parent f,D.address f) → e = f)
      (bounded : added.card ≤ width)
      (tested : ∀ S ∈ queries, (usingVariable D added S).Nonempty →
        ((through D.face (retained D W discarded dropped) S).card:ℝ) < threshold S) :
      Prefix queries threshold width ((parents \ dropped) ∪ newParents) (retained D W discarded dropped ∪ added)

private theorem prefix_invariant {queries threshold width parents W}
    (h : Prefix D queries threshold width parents W) (nonneg : ∀ S ∈ queries, 0 ≤ threshold S) :
    (∀ e ∈ W, D.dependencies e ⊆ parents) ∧ Set.InjOn (fun e => (D.parent e,D.address e)) (W : Set E) ∧
    ∀ S ∈ queries, ((usingVariable D W S).card:ℝ) ≤ threshold S+width := by
  induction h with
  | start parents =>
    simp [usingVariable,through]
    exact fun S hs => add_nonneg (nonneg S hs) (Nat.cast_nonneg _)
  | @replace parents W h dropped newParents discarded added available addresses bounded tested ih =>
    let kept := retained D W discarded dropped
    have sub : kept ⊆ W := retained_subset D ..
    obtain ⟨valid,unique,var⟩ := ih
    refine ⟨?_,?_,?_⟩
    · intro e he
      rcases Finset.mem_union.mp he with hold|hnew
      · intro parent hdep
        exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨valid e (sub hold) hdep,
          Finset.disjoint_left.mp (Finset.mem_filter.mp hold).2 hdep⟩)
      · exact available e hnew
    · intro e he f hf eq
      rcases Finset.mem_union.mp he with h1|h1
      · rcases Finset.mem_union.mp hf with h2|h2
        · exact unique (sub h1) (sub h2) eq
        · exact (addresses f h2 e (Finset.mem_union_left _ h1) eq.symm).symm
      · exact addresses e h1 f hf eq
    · intro S hS
      have split : usingVariable D (kept ∪ added) S = usingVariable D kept S ∪ usingVariable D added S := by
        simp only [usingVariable,through,Finset.filter_union]
      rw [split]
      by_cases newVar : (usingVariable D added S).Nonempty
      · have hcast := Nat.cast_le (α := ℝ).mpr (Finset.card_union_le (usingVariable D kept S) (usingVariable D added S))
        have prior := (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card
          (show usingVariable D kept S ⊆ through D.face kept S from Finset.filter_subset ..))).trans (tested S hS newVar).le
        have small : (usingVariable D added S).card ≤ width := (Finset.card_le_card
          ((Finset.filter_subset ..).trans (Finset.filter_subset ..))).trans bounded
        push_cast at hcast
        exact hcast.trans (add_le_add prior (Nat.cast_le.mpr small))
      · rw [Finset.not_nonempty_iff_eq_empty.mp newVar,Finset.union_empty]
        have mono : usingVariable D kept S ⊆ usingVariable D W S :=
          Finset.filter_subset_filter _ (Finset.filter_subset_filter _ sub)
        exact (Nat.cast_le.mpr (Finset.card_le_card mono)).trans (var S hS)


/-- Every surviving incidence still refers to its original live versions of
all lower inputs, even if a later record used the same physical labels. -/
theorem live_dependencies {queries threshold width parents W}
    (h : Prefix D queries threshold width parents W) (nonneg : ∀ S ∈ queries, 0 ≤ threshold S) :
    ∀ e ∈ W, D.dependencies e ⊆ parents := (prefix_invariant D h nonneg).1

/-- At every prefix, old-only incidences inject into the live parent incidences
times their child addresses. The variable-using load costs at most the saturation
threshold and one batch. These bounds have no parameter counting prior issues. -/
theorem replacement_loads [Fintype J] {queries threshold width parents W}
    (h : Prefix D queries threshold width parents W) (nonneg : ∀ S ∈ queries, 0 ≤ threshold S) :
    ∀ S ∈ queries,
      (oldOnly D W S).card ≤ (through D.parentFace parents S).card * Fintype.card J ∧
      ((usingVariable D W S).card:ℝ) ≤ threshold S+width ∧
      ((through D.face W S).card:ℝ) ≤
        (through D.parentFace parents S).card * (Fintype.card J:ℝ) + threshold S+width := by
  classical
  obtain ⟨valid,unique,var⟩ := prefix_invariant D h nonneg
  intro S hS
  have old := Finset.card_le_card_of_injOn (s := oldOnly D W S)
    (t := through D.parentFace parents S ×ˢ (Finset.univ : Finset J))
    (fun e => (D.parent e,D.address e)) (by
      intro e he
      obtain ⟨h,old⟩ := Finset.mem_filter.mp he
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨valid e (Finset.mem_filter.mp h).1 (D.parent_mem e),
        old.trans (D.old_in_parent e)⟩,Finset.mem_univ _⟩)
    (fun _ hx _ hy eq => unique (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
      (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1 eq)
  rw [Finset.card_product,Finset.card_univ] at old
  refine ⟨old,var S hS,?_⟩
  rw [← split_load D W S,Nat.cast_add]
  have cast : ((oldOnly D W S).card:ℝ) ≤ (through D.parentFace parents S).card * (Fintype.card J:ℝ) := by exact_mod_cast old
  linarith only [cast,var S hS]

/-- With saturation tested at half the target budget, the old-only charge and
one placement must fit in the remaining half. -/
theorem half_budget [Fintype J] {queries width parents W} (budget : Finset V → ℝ)
    (h : Prefix D queries (fun S => budget S/2) width parents W)
    (nonneg : ∀ S ∈ queries, 0 ≤ budget S)
    (room : ∀ S ∈ queries, (through D.parentFace parents S).card*(Fintype.card J:ℝ)+width ≤ budget S/2) :
    ∀ S ∈ queries, ((through D.face W S).card:ℝ) ≤ budget S := by
  intro S hs
  have cap := (replacement_loads D h (fun T ht => div_nonneg (nonneg T ht) (by norm_num)) S hs).2.2
  linarith only [cap,room S hs]

omit [DecidableEq E] in
/-- Number of saturated j-sets extending the specified old labels C, charged
by the actual c-degree times the exact per-occurrence binomial coefficient. -/
theorem saturated_extensions (face : E → Finset V) (W : Finset E) (ambient C : Finset V)
    (k j : ℕ) (rank : ∀ e ∈ W, (face e).card = k) (t : ℝ) :
    let saturated := (ambient.powersetCard j).filter fun S => C ⊆ S ∧ t ≤ ((through face W S).card:ℝ)
    saturated.card*t ≤ (through face W C).card * (((k-C.card).choose (j-C.card)):ℝ) := by
  classical
  intro saturated
  let incident (S : Finset V) (e : E) := S ⊆ face e
  have top (S : Finset V) (hS : S ∈ saturated) :
      t ≤ (((through face W C).bipartiteAbove incident S).card:ℝ) := by
    obtain ⟨_,cs,load⟩ := Finset.mem_filter.mp hS
    have eq : (through face W C).bipartiteAbove incident S = through face W S := by
      ext e
      simp only [Finset.mem_bipartiteAbove,through,Finset.mem_filter,incident]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,cs.trans h.2⟩,h.2⟩⟩
    rwa [eq]
  have bottom (e : E) (he : e ∈ through face W C) :
      ((saturated.bipartiteBelow incident e).card:ℝ) ≤ ((k-C.card).choose (j-C.card):ℕ) := by
    apply Nat.cast_le.mpr
    obtain ⟨hw,cs⟩ := Finset.mem_filter.mp he
    have upper {S : Finset V} (hs : S ∈ saturated.bipartiteBelow incident e) :
        C ⊆ S ∧ S ⊆ face e ∧ S.card = j := by
      obtain ⟨hs,sub⟩ := Finset.mem_filter.mp hs
      obtain ⟨mem,hc,_⟩ := Finset.mem_filter.mp hs
      exact ⟨hc,sub,(Finset.mem_powersetCard.mp mem).2⟩
    have bound := Finset.card_le_card_of_injOn (s := saturated.bipartiteBelow incident e)
      (t := ((face e) \ C).powersetCard (j-C.card)) (fun S => S \ C)
      (fun S hs => Finset.mem_powersetCard.mpr ⟨fun _ hx => Finset.mem_sdiff.mpr
        ⟨(upper hs).2.1 (Finset.mem_sdiff.mp hx).1,(Finset.mem_sdiff.mp hx).2⟩,
        by rw [Finset.card_sdiff_of_subset (upper hs).1,(upper hs).2.2]⟩)
      (fun S hs T ht eq => by
        simpa only [Finset.sdiff_union_of_subset (upper hs).1,Finset.sdiff_union_of_subset (upper ht).1]
          using congrArg (· ∪ C) eq)
    simpa only [Finset.card_powersetCard,Finset.card_sdiff_of_subset cs,rank e hw] using bound
  simpa only [nsmul_eq_mul] using Finset.card_nsmul_le_card_nsmul (r := incident) top bottom


omit [DecidableEq E] in
/-- Substitution of the paper's two degree scales gives the finite forbidden
extension count. The common factor η cancels, including when the top-level
load is scaled by ε. -/
theorem saturated_extensions_scaled (face : E → Finset V) (W : Finset E) (ambient C : Finset V)
    (k j : ℕ) (hcj : C.card ≤ j) (hjk : j ≤ k) (rank : ∀ e ∈ W, (face e).card = k)
    {n η Bc Bj : ℝ} (hn : 0 < n) (hη : 0 < η) (hBj : 0 < Bj)
    (load : ((through face W C).card:ℝ) ≤ Bc*η*n^(k-C.card)) :
    let t := Bj*η*n^(k-j)/2
    let saturated := (ambient.powersetCard j).filter fun S => C ⊆ S ∧ t ≤ ((through face W S).card:ℝ)
    (saturated.card:ℝ) ≤ (2*((k-C.card).choose (j-C.card):ℝ)*Bc/Bj)*n^(j-C.card) := by
  intro t sat
  have pos : 0 < t := by dsimp only [t]; positivity
  apply le_of_mul_le_mul_right _ pos
  apply (saturated_extensions face W ambient C k j rank t).trans
  apply (mul_le_mul_of_nonneg_right load (Nat.cast_nonneg ((k-C.card).choose (j-C.card)))).trans
  have powers : n^(k-C.card) = n^(j-C.card)*n^(k-j) := by
    rw [← pow_add,show j-C.card+(k-j) = k-C.card by omega]
  rw [powers]
  dsimp only [t]
  apply le_of_eq
  field_simp

end DesignThresholds.Replacement
