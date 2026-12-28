module

public import Mathlib.Data.Finsupp.SMul
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The signed partite lift on one set of parts (§4). Physical rows are finite
sets of labelled parts, and integer coefficients are collected by pushforward. -/
noncomputable section
namespace DesignThresholds.PartiteLift
variable {K V : Type*} [DecidableEq K] [DecidableEq V]
abbrev Row (K V : Type*) := Finset (K × V)
abbrev SignedRows (K V : Type*) := Row K V →₀ ℤ

/-- Restriction of a labelled row to a specified set of parts. -/
def restrict (J : Finset K) (t : Row K V) := t.filter fun x => x.1 ∈ J

def marginal (J : Finset K) (a : SignedRows K V) := Finsupp.mapDomain (restrict J) a

/-- Fill missing parts by the chosen private labels. -/
def pad (A I : Finset K) (z : K → V) (t : Row K V) :=
  restrict I t ∪ (A \ I).image (fun i => (i,z i))

theorem mem_pad {A I : Finset K} {z : K → V} {t : Row K V} (x : K × V) :
    x ∈ pad A I z t ↔ (x ∈ t ∧ x.1 ∈ I) ∨ (x.1 ∈ A ∧ x.1 ∉ I ∧ x.2 = z x.1) := by
  rcases x with ⟨i,v⟩
  simp only [pad,restrict,Finset.mem_union,Finset.mem_filter,Finset.mem_image,Finset.mem_sdiff,Prod.mk.injEq]
  aesop

private theorem restrict_pad {A D I : Finset K} (h : D ⊆ A) (z : K → V) :
    restrict D ∘ pad A I z = pad D (I ∩ D) z := by
  funext t
  ext x
  simp only [Function.comp_apply,restrict,Finset.mem_filter,mem_pad,Finset.mem_inter]
  have := @h x.1
  tauto

private theorem pad_restrict (A I : Finset K) (z : K → V) :
    pad A I z ∘ restrict I = pad A I z := by
  funext t
  ext x
  simp [mem_pad,restrict]

omit [DecidableEq V] in
theorem marginal_marginal {I J : Finset K} (h : I ⊆ J) (a : SignedRows K V) :
    marginal I (marginal J a) = marginal I a := by
  unfold marginal
  rw [← Finsupp.mapDomain_comp]
  congr 1
  funext t
  ext x
  simp only [Function.comp_apply,restrict,Finset.mem_filter]
  have := @h x.1
  tauto

/-- Compatibility on all proper subtypes; the reflexive projection simply
requires that each input is already on its own parts. -/
def Compatible (A : Finset K) (B : Finset K → SignedRows K V) : Prop :=
  ∀ I ⊆ A, I ≠ A → ∀ J ⊆ I, marginal J (B I) = B J

/-- Signed alternating sum of lower-order rows padded by private labels.
Writing the top term as zero makes paired cancellation explicit. -/
def term (A : Finset K) (z : K → V) (B : Finset K → SignedRows K V)
    (I : Finset K) : SignedRows K V :=
  if I = A then 0 else ((-1:ℤ)^(A.card-1-I.card)) • Finsupp.mapDomain (pad A I z) (B I)

def lift (A : Finset K) (z : K → V) (B : Finset K → SignedRows K V) : SignedRows K V :=
  ∑ I ∈ A.powerset, term A z B I

private theorem pad_push {A D I : Finset K} (sub : D ⊆ A) (z : K → V) (a : SignedRows K V) :
    marginal D (Finsupp.mapDomain (pad A I z) a) = Finsupp.mapDomain (pad D (I ∩ D) z) a := by
  rw [marginal,← Finsupp.mapDomain_comp,restrict_pad sub]

/-- Projection of a padded array depends only on the common part type. -/
theorem marginal_pad {A J I : Finset K} (sub : J ⊆ A) (z : K → V) (a : SignedRows K V) :
    marginal J (Finsupp.mapDomain (pad A I z) a) =
      Finsupp.mapDomain (pad J (I ∩ J) z) (marginal (I ∩ J) a) := by
  rw [pad_push sub,marginal,← Finsupp.mapDomain_comp,pad_restrict]

/-- Erasing one part pairs the terms I and I∪{a}. Only the complementary
codimension-one input survives. -/
theorem lift_erase {A : Finset K} (z : K → V) {B : Finset K → SignedRows K V}
    (ok : Compatible A B) {a : K} (ha : a ∈ A) : marginal (A.erase a) (lift A z B) = B (A.erase a) := by
  classical
  let D := A.erase a
  have dsub : D ⊆ A := Finset.erase_subset ..
  have ad : a ∉ D := Finset.notMem_erase a A
  have addA : insert a D = A := Finset.insert_erase ha
  have dA : D ≠ A := fun h => ad (h.symm ▸ ha)
  have dcard : D.card + 1 = A.card := Finset.card_erase_add_one ha
  let emit (I : Finset K) := marginal D (term A z B I)
  have pair (I) (hI : I ∈ D.powerset) : emit I + emit (insert a I) = if I = D then B D else 0 := by
    have sub := Finset.mem_powerset.mp hI
    have ai : a ∉ I := fun h => ad (sub h)
    have iA : I ≠ A := fun h => ai (h.symm ▸ ha)
    have cut : (insert a I) ∩ D = I := by ext x; by_cases h : x = a <;> simp [h,ad,ai,Finset.inter_eq_left.mpr sub]
    by_cases top : I = D
    · subst I
      simp only [emit,term,ite_eq_right dA,addA,ite_true,marginal,Finsupp.mapDomain_zero,add_zero]
      have idpad : pad D D z = restrict D := by funext t; simp [pad]
      have sign : A.card-1-D.card = 0 := by omega
      rw [sign,pow_zero,one_smul,← Finsupp.mapDomain_comp,restrict_pad dsub,Finset.inter_self,idpad]
      exact ok D dsub dA D Finset.Subset.rfl
    · have iA' : insert a I ≠ A := by
        intro heq
        have h := congrArg (fun s : Finset K => s ∩ D) heq
        change insert a I ∩ D = A ∩ D at h
        rw [cut,Finset.inter_eq_right.mpr dsub] at h
        exact top h
      have strict : I.card < D.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,top⟩)
      have sign : A.card-1-I.card = (A.card-1-(insert a I).card)+1 := by
        rw [Finset.card_insert_of_notMem ai]
        omega
      have cover : insert a I ⊆ A := Finset.insert_subset ha (sub.trans dsub)
      have agree := ok (insert a I) cover iA' I (Finset.subset_insert ..)
      have push : Finsupp.mapDomain (pad D I z) (B (insert a I)) = Finsupp.mapDomain (pad D I z) (B I) := by
        rw [← agree,marginal,← Finsupp.mapDomain_comp,pad_restrict]
      simp only [emit,term,ite_eq_right iA,ite_eq_right iA',ite_eq_right top,marginal,Finsupp.mapDomain_smul]
      rw [← Finsupp.mapDomain_comp,← Finsupp.mapDomain_comp,restrict_pad dsub,restrict_pad dsub,
        Finset.inter_eq_left.mpr sub,cut,push,sign,pow_succ,mul_neg_one,neg_smul,neg_add_cancel]
  unfold lift marginal
  rw [Finsupp.mapDomain_finsetSum]
  change (∑ I ∈ A.powerset, emit I) = B D
  conv_lhs => arg 1; rw [← addA]
  rw [Finset.sum_powerset_insert ad,← Finset.sum_add_distrib]
  simp only [Finset.sum_congr rfl pair,Finset.sum_ite_eq',Finset.mem_powerset.mpr Finset.Subset.rfl,ite_true]

/-- Every proper marginal, including projection to the empty type, is exactly
its prescribed input. -/
theorem lift_marginal {A J : Finset K} (z : K → V) {B : Finset K → SignedRows K V}
    (ok : Compatible A B) (sub : J ⊆ A) (proper : J ≠ A) : marginal J (lift A z B) = B J := by
  obtain ⟨a,ha,aj⟩ := Finset.not_subset.mp fun rev => proper (Finset.Subset.antisymm sub rev)
  have hJ : J ⊆ A.erase a := Finset.subset_erase.mpr ⟨sub,aj⟩
  rw [← marginal_marginal hJ,lift_erase z ok ha]
  exact ok _ (Finset.erase_subset ..) (fun h => Finset.notMem_erase a A (h.symm ▸ ha)) J hJ

/-- Every nonzero coefficient comes from a literal padded occurrence at a
proper subtype, even when other occurrences at that row cancel. -/
theorem lift_support {A : Finset K} {z : K → V} {B : Finset K → SignedRows K V}
    {t : Row K V} (ht : t ∈ (lift A z B).support) :
    ∃ I ⊆ A, I ≠ A ∧ ∃ u ∈ (B I).support, pad A I z u = t := by
  obtain ⟨I,hI,hterm⟩ := Finsupp.mem_support_finsetSum t ht
  by_cases eq : I = A
  · simp [term,eq] at hterm
  · rw [term,ite_eq_right eq] at hterm
    obtain ⟨u,hu,ht⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.support_smul hterm))
    exact ⟨I,Finset.mem_powerset.mp hI,eq,u,hu,ht⟩

/-- Each new row uses a private label and all its old labels lie together in
one support row on a codimension-one predecessor, including at rank one. -/
theorem lift_old_support {A : Finset K} {z : K → V} {B : Finset K → SignedRows K V}
    (ok : Compatible A B) (old : Finset (K × V)) (fresh : ∀ i ∈ A, (i,z i) ∉ old)
    {t : Row K V} (ht : t ∈ (lift A z B).support) :
    ∃ i ∈ A, (i,z i) ∈ t ∧ ∃ p ∈ (B (A.erase i)).support, t ∩ old ⊆ p := by
  obtain ⟨I,hIA,proper,u,hu,rfl⟩ := lift_support ht
  obtain ⟨i,hi,hiI⟩ := Finset.not_subset.mp fun h => proper (Finset.Subset.antisymm hIA h)
  have sub : I ⊆ A.erase i := Finset.subset_erase.mpr ⟨hIA,hiI⟩
  have h := ok (A.erase i) (Finset.erase_subset ..) (fun eq => Finset.notMem_erase i A (eq.symm ▸ hi)) I sub
  rw [← h] at hu
  obtain ⟨p,hp,ep⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hu)
  refine ⟨i,hi,(mem_pad _).mpr (Or.inr ⟨hi,hiI,rfl⟩),p,hp,?_⟩
  intro x hx
  obtain ⟨inpad,o⟩ := Finset.mem_inter.mp hx
  rcases (mem_pad _).mp inpad with xold | ⟨ax,_,zv⟩
  · exact (Finset.filter_subset ..) (ep.symm ▸ xold.1 : x ∈ restrict I p)
  · have eq : x = (x.1,z x.1) := Prod.ext rfl zv
    exact False.elim (fresh x.1 ax (eq ▸ o))

/-- A physical row uses each part of its type exactly once. -/
def Typed (A : Finset K) (t : Row K V) := t.image Prod.fst = A ∧ Set.InjOn Prod.fst (t : Set (K × V))

theorem typed_pad {A I : Finset K} (sub : I ⊆ A) (z : K → V) {t : Row K V}
    (typed : Typed I t) : Typed A (pad A I z t) := by
  constructor
  · ext i
    constructor
    · intro hi
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
      exact ((mem_pad _).mp hx).elim (fun h => sub h.2) (fun h => h.1)
    · intro hi
      by_cases old : i ∈ I
      · obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp (typed.1.symm ▸ old)
        exact Finset.mem_image.mpr ⟨x,(mem_pad _).mpr (Or.inl ⟨hx,eq ▸ old⟩),eq⟩
      · exact Finset.mem_image.mpr ⟨(i,z i),(mem_pad _).mpr (Or.inr ⟨hi,old,rfl⟩),rfl⟩
  · intro x hx y hy eq
    rcases (mem_pad _).mp hx with xo | xn <;> rcases (mem_pad _).mp hy with yo | yn
    · exact typed.2 xo.1 yo.1 eq
    · exact False.elim (yn.2.1 (eq ▸ xo.2))
    · exact False.elim (xn.2.1 (eq.symm ▸ yo.2))
    · exact Prod.ext eq (xn.2.2.trans ((congrArg z eq).trans yn.2.2.symm))

theorem typed_lift {A : Finset K} {z : K → V} {B : Finset K → SignedRows K V}
    (input : ∀ I ⊆ A, I ≠ A → ∀ t ∈ (B I).support, Typed I t)
    {t : Row K V} (ht : t ∈ (lift A z B).support) : Typed A t := by
  obtain ⟨I,sub,ne,u,hu,rfl⟩ := lift_support ht
  exact typed_pad sub z (input I sub ne u hu)

omit [DecidableEq V] in
theorem restrict_parts {A I : Finset K} (h : I ⊆ A) {t : Row K V} (typed : Typed A t) :
    (restrict I t).image Prod.fst = I := by
  ext i
  constructor
  · intro hi
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_filter.mp hx).2
  · intro hi
    obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp (typed.1.symm ▸ h hi)
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,eq ▸ hi⟩,eq⟩

omit [DecidableEq V] in
theorem typed_restrict {A I : Finset K} (h : I ⊆ A) {t : Row K V} (typed : Typed A t) :
    Typed I (restrict I t) := ⟨restrict_parts h typed,typed.2.mono (Finset.filter_subset ..)⟩

/-- The signed inclusion projection to all physical j-sets. -/
def inclusion (j : ℕ) (a : SignedRows K V) : SignedRows K V :=
  ∑ t ∈ a.support, ∑ u ∈ t.powersetCard j, Finsupp.single u (a t)

/-- For a transversal row on A, its physical j-subsets are its restrictions
to j-element subsets of A, without multiplicity. -/
theorem inclusion_eq_marginals {A : Finset K} {B : SignedRows K V} (j : ℕ)
    (typed : ∀ t ∈ B.support, Typed A t) :
    inclusion j B = ∑ I ∈ A.powersetCard j, marginal I B := by
  classical
  unfold inclusion
  calc
    _ = ∑ t ∈ B.support, ∑ I ∈ A.powersetCard j, Finsupp.single (restrict I t) (B t) := by
      apply Finset.sum_congr rfl
      intro t ht
      have h := typed t ht
      have bij : (A.powersetCard j).image (fun I => restrict I t) = t.powersetCard j := by
        ext u
        constructor
        · intro hu
          obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨sub,hj⟩ := Finset.mem_powersetCard.mp hI
          refine Finset.mem_powersetCard.mpr ⟨Finset.filter_subset ..,?_⟩
          have htI := typed_restrict sub h
          rw [← Finset.card_image_of_injOn htI.2,htI.1,hj]
        · intro hu
          obtain ⟨ht,hj⟩ := Finset.mem_powersetCard.mp hu
          refine Finset.mem_image.mpr ⟨u.image Prod.fst,Finset.mem_powersetCard.mpr
            ⟨h.1 ▸ Finset.image_subset_image ht,(Finset.card_image_of_injOn (h.2.mono ht)).trans hj⟩,?_⟩
          ext x
          constructor
          · intro hx
            obtain ⟨hx,fi⟩ := Finset.mem_filter.mp hx
            obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp fi
            exact (h.2 (ht hy) hx eq) ▸ hy
          · intro hx
            exact Finset.mem_filter.mpr ⟨ht hx,Finset.mem_image_of_mem Prod.fst hx⟩
      rw [← bij,Finset.sum_image]
      intro I hI J hJ eq
      have same := congrArg (Finset.image Prod.fst) eq
      simpa only [restrict_parts (Finset.mem_powersetCard.mp hI).1 h,
        restrict_parts (Finset.mem_powersetCard.mp hJ).1 h] using same
    _ = _ := by rw [Finset.sum_comm]; rfl

/-- Full inclusion projection in the notation D_kj of §4. -/
theorem lift_inclusion {A : Finset K} (z : K → V) {B : Finset K → SignedRows K V}
    (ok : Compatible A B) (shape : ∀ I ⊆ A, I ≠ A → ∀ t ∈ (B I).support, Typed I t)
    (j : ℕ) (hj : j < A.card) :
    inclusion j (lift A z B) = ∑ I ∈ A.powersetCard j, B I := by
  rw [inclusion_eq_marginals j (fun _ h => typed_lift shape h)]
  apply Finset.sum_congr rfl
  intro I hI
  obtain ⟨sub,hsize⟩ := Finset.mem_powersetCard.mp hI
  exact lift_marginal z ok sub (fun eq => hj.ne (hsize.symm.trans (congrArg Finset.card eq)))

end DesignThresholds.PartiteLift
