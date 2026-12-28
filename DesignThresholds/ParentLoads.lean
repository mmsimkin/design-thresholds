module

public import DesignThresholds.PlacementBounds
public import DesignThresholds.Isolation
public import DesignThresholds.OrdinaryRecords
public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

/-! Old-source loads for the ordinary filling, face-copy and rooted-absorber stages of §4. -/
noncomputable section
namespace DesignThresholds.Replacement
attribute [local instance] Classical.propDecidable

variable {V U I T : Type*} [DecidableEq V] [DecidableEq I] [DecidableEq T]

/-- Each parent row has a lower support occurrence and an abstract extension.
Physical labels may repeat across different lower occurrences. -/
theorem rows_through (parents : Finset U) (parentFace : U → Finset V) (lower : Finset I)
    (lowerFace : I → Finset V) (extensions : I → Finset T) (code : U → I × T)
    (unique : Set.InjOn code parents)
    (valid : ∀ u∈parents, (code u).1 ∈ lower ∧ (code u).2 ∈ extensions (code u).1 ∧
      parentFace u ⊆ lowerFace (code u).1)
    {d : ℝ} (capacity : ∀ i∈lower, ((extensions i).card:ℝ) ≤ d) (C : Finset V) :
    ((through parentFace parents C).card:ℝ) ≤ (through lowerFace lower C).card*d := by
  classical
  let L := through lowerFace lower C
  let pairs (i : I) := (extensions i).image (Prod.mk i)
  have bound := Finset.card_le_card_of_injOn (s := through parentFace parents C) (t := L.biUnion pairs) code
    (by
      intro u hu
      obtain ⟨mem,sub⟩ := Finset.mem_filter.mp hu
      obtain ⟨low,exts,phys⟩ := valid u mem
      exact Finset.mem_biUnion.mpr ⟨(code u).1,Finset.mem_filter.mpr ⟨low,sub.trans phys⟩,
        Finset.mem_image.mpr ⟨(code u).2,exts,rfl⟩⟩)
    (unique.mono (Finset.filter_subset ..))
  have hs := Nat.cast_le (α := ℝ).mpr (bound.trans Finset.card_biUnion_le)
  push_cast at hs
  apply hs.trans
  have hsum : ∀ i∈L, ((pairs i).card:ℝ) ≤ d := fun i hi =>
    (Nat.cast_le.mpr Finset.card_image_le).trans (capacity i (Finset.mem_filter.mp hi).1)
  simpa [L] using Finset.sum_le_sum hsum

/-- One rank of ordinary filling. A lower physical row has rank h and lies
over an abstract h-set. It can be reused in at most L η n abstract extensions.
The right side is precisely the source bound for `loads_before_placement`.
For lower ranks take η=1. For top-rank copies take η=ε. -/
theorem filling_source (parents : Finset U) (parentFace : U → Finset V) (lower : Finset I)
    (lowerFace : I → Finset V) (extensions : I → Finset T) (code : U → I × T)
    (unique : Set.InjOn code parents)
    (valid : ∀ u∈parents, (code u).1 ∈ lower ∧ (code u).2 ∈ extensions (code u).1 ∧
      parentFace u ⊆ lowerFace (code u).1)
    (h n mult : ℕ) {K L η : ℝ} (hK : 0≤K) (hL : 0≤L) (hη : 0≤η)
    (rank : ∀ i∈lower, (lowerFace i).card=h)
    (degree : ∀ C : Finset V, C.card≤h → ((through lowerFace lower C).card:ℝ) ≤ K*(n:ℝ)^(h-C.card))
    (exts : ∀ i∈lower, ((extensions i).card:ℝ) ≤ L*η*n)
    (C : Finset V) :
    (through parentFace parents C).card*(mult:ℝ) ≤ (K*L*mult)*η*(n:ℝ)^(h+1-C.card) := by
  have bound := rows_through parents parentFace lower lowerFace extensions code unique valid exts C
  by_cases small : C.card≤h
  · have cap := mul_le_mul_of_nonneg_right (degree C small)
        (mul_nonneg (mul_nonneg hL hη) (Nat.cast_nonneg n))
    apply (mul_le_mul_of_nonneg_right (bound.trans cap) (Nat.cast_nonneg mult)).trans_eq
    rw [show h+1-C.card=(h-C.card)+1 by omega,pow_succ]
    ring
  · have empty : through lowerFace lower C = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨mem,sub⟩ := Finset.mem_filter.mp hi
      exact small ((Finset.card_le_card sub).trans_eq (rank i mem))
    rw [empty,Finset.card_empty,Nat.cast_zero,zero_mul] at bound
    exact (mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg mult)).trans (by rw [zero_mul]; positivity)
/-- In the complete ordinary host a fixed h-set has at most n extensions,
uniformly over any retained sublist of (h+1)-sets. -/
theorem ordinary_extensions {n h : ℕ} (Y : Finset (Finset (Fin n))) (rank : Y ⊆ ordinary n (h+1))
    (I : Finset (Fin n)) (size : I.card=h) : (star Y I).card≤n := by
  have sub := Finset.card_le_card (Finset.filter_subset_filter (I⊆·) rank)
  change (star Y I).card ≤ (star (ordinary n (h+1)) I).card at sub
  rw [card_ordinary_star I (by omega),size,show h+1-h=1 by omega,Nat.choose_one_right] at sub
  exact sub.trans (Nat.sub_le ..)

/-- Identity records on physical k-sets have the ordinary degree bound,
including c=k, even when all existing physical identities are retained. -/
theorem identity_source {n k : ℕ} (X : Finset (Finset (Fin n))) (rank : X⊆ordinary n k)
    (C : Finset (Fin n)) (sc : C.card≤k) : (through id X C).card ≤ n^(k-C.card) := by
  have sub := Finset.card_le_card (Finset.filter_subset_filter (C⊆·) rank)
  change (through id X C).card ≤ (star (ordinary n k) C).card at sub
  rw [card_ordinary_star C sc] at sub
  exact sub.trans ((Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left (Nat.sub_le ..) _))

/-- Ridge bounds on a simple ordinary family imply its full lower degree
scale, retaining the same coefficient λ at each rank. -/
theorem below_ridge {n h : ℕ} (X : Finset (Finset (Fin n))) (rank : X⊆ordinary n (h+1))
    {a : ℝ} (ha : 0≤a) (ridge : ∀ R : Finset (Fin n), R.card=h → ((star X R).card:ℝ)≤a*n)
    (C : Finset (Fin n)) (small : C.card≤h) : ((through id X C).card:ℝ) ≤ a*(n:ℝ)^(h+1-C.card) := by
  classical
  let ridges := star (ordinary n h) C
  have sub : through id X C ⊆ ridges.biUnion (star X) := by
    intro S hs
    obtain ⟨mem,inc⟩ := Finset.mem_filter.mp hs
    have hS := mem_ordinary.mp (rank mem)
    obtain ⟨R,cr,rs,sz⟩ := Finset.exists_subsuperset_card_eq inc small (by dsimp at hS ⊢; omega)
    exact Finset.mem_biUnion.mpr ⟨R,Finset.mem_filter.mpr ⟨mem_ordinary.mpr sz,cr⟩,
      Finset.mem_filter.mpr ⟨mem,rs⟩⟩
  have bound := Nat.cast_le (α := ℝ).mpr ((Finset.card_le_card sub).trans Finset.card_biUnion_le)
  push_cast at bound
  have each : ∀ R∈ridges, ((star X R).card:ℝ) ≤ a*n := fun R hr => ridge R (mem_ordinary.mp (Finset.mem_filter.mp hr).1)
  have cap : (∑ R∈ridges, ((star X R).card:ℝ)) ≤ ridges.card*(a*n) := by simpa using Finset.sum_le_sum each
  have count : ridges.card ≤ n^(h-C.card) := identity_source _ (Finset.Subset.refl _) C small
  apply (bound.trans cap).trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) (by positivity)).trans_eq ?_)
  rw [show h+1-C.card=(h-C.card)+1 by omega,pow_succ,Nat.cast_pow]
  ring

/-- Concrete live sources used to charge children. A lower occurrence already
identifies its abstract and physical (possibly signed, repeated) row. -/
def parentRows (lower : Finset I) (extensions : I → Finset T) : Finset (I×T) :=
  lower.biUnion fun i => (extensions i).image (Prod.mk i)

@[simp] theorem mem_parentRows (lower : Finset I) (extensions : I → Finset T) (z : I×T) :
    z∈parentRows lower extensions ↔ z.1∈lower ∧ z.2∈extensions z.1 := by
  rcases z with ⟨i,t⟩
  simp [parentRows]

/-- The old-parent load in a rank-(h+1) record family, including identities
and labelled lower occurrences reused by abstract extensions. The live parent
set can be an arbitrary subfamily after record deletions. -/
theorem level_source {n h : ℕ} (fixed : Finset (Finset (Fin n))) (lower : Finset I)
    (lowerFace : I → Finset (Fin n)) (extensions : I → Finset T)
    (parents : Finset (Finset (Fin n) ⊕ (I×T))) (live : parents ⊆ fixed.disjSum (parentRows lower extensions))
    (mult : ℕ) {H K L η : ℝ} (hK : 0≤K) (hL : 0≤L) (hη : 0≤η)
    (rank : ∀ i∈lower, (lowerFace i).card=h)
    (degree : ∀ C : Finset (Fin n), C.card≤h → ((through lowerFace lower C).card:ℝ) ≤ K*(n:ℝ)^(h-C.card))
    (exts : ∀ i∈lower, ((extensions i).card:ℝ) ≤ L*η*n)
    (C : Finset (Fin n)) (ident : ((through id fixed C).card:ℝ) ≤ H*η*(n:ℝ)^(h+1-C.card)) :
    (through (Sum.elim id (lowerFace ∘ Prod.fst)) parents C).card*(mult:ℝ) ≤
      ((H+K*L)*mult)*η*(n:ℝ)^(h+1-C.card) := by
  classical
  let rows := parentRows lower extensions
  have dep := filling_source rows (lowerFace ∘ Prod.fst) lower lowerFace extensions id (fun _ _ _ _ eq => eq)
    (fun u hu => ⟨((mem_parentRows _ _ u).mp hu).1,((mem_parentRows _ _ u).mp hu).2,Finset.Subset.refl _⟩)
    h n mult hK hL hη rank degree exts C
  have sub : through (Sum.elim id (lowerFace ∘ Prod.fst)) parents C ⊆
      (through id fixed C).disjSum (through (lowerFace ∘ Prod.fst) rows C) := by
    intro u hu
    obtain ⟨hu,cs⟩ := Finset.mem_filter.mp hu
    have existsRow := live hu
    cases u with
    | inl f => exact Finset.inl_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨Finset.inl_mem_disjSum.mp existsRow,cs⟩)
    | inr t => exact Finset.inr_mem_disjSum.mpr (Finset.mem_filter.mpr ⟨Finset.inr_mem_disjSum.mp existsRow,cs⟩)
  have card := Nat.cast_le (α := ℝ).mpr (Finset.card_le_card sub)
  rw [Finset.card_disjSum,Nat.cast_add] at card
  apply (mul_le_mul_of_nonneg_right card (Nat.cast_nonneg mult)).trans
  rw [add_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_right ident (Nat.cast_nonneg mult)) dep).trans_eq (by ring)
omit [DecidableEq T] in
/-- For one physical copy face, each containing piece is charged to its unique
underlying abstract face. This applies also to actual faces X treated as
singleton copies, repeated abstract candidates, and any surviving subfamily. -/
theorem piece_sharing {F A : Type*} [DecidableEq F] [DecidableEq A]
    (live : Finset T) (boundary : T → Finset A) (copy : A → Finset F)
    (disjoint : ∀ a b, a≠b → Disjoint (copy a) (copy b))
    (B : ℕ) (load : ∀ a, (live.filter (a∈boundary ·)).card≤B) (f : F) :
    (live.filter (fun t => f ∈ (boundary t).biUnion copy)).card≤B := by
  classical
  by_cases owner : ∃ a, f∈copy a
  · obtain ⟨a,af⟩ := owner
    apply (Finset.card_le_card ?_).trans (load a)
    intro t ht
    obtain ⟨mem,piece⟩ := Finset.mem_filter.mp ht
    obtain ⟨b,hb,present⟩ := Finset.mem_biUnion.mp piece
    have eq : b=a := Classical.byContradiction (fun ne => Finset.disjoint_left.mp (disjoint b a ne) present af)
    exact Finset.mem_filter.mpr ⟨mem,eq ▸ hb⟩
  · have empty : live.filter (fun t => f ∈ (boundary t).biUnion copy) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨a,_,present⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp ht).2
      exact owner ⟨a,present⟩
    rw [empty,Finset.card_empty]
    exact Nat.zero_le _

/-- The actual physical source bound for rooted absorbers. Each row is a pair
(physical face, labelled candidate piece). The sparse physical ridge estimate
is propagated to every lower query and multiplied only by abstract candidate
load and the bounded number of child addresses. -/
theorem absorber_source {A : Type*} [DecidableEq A] {n h : ℕ}
    (pool : Finset (Finset (Fin n))) (rank : pool⊆ordinary n (h+1))
    (live : Finset T) (boundary : T→Finset A) (copy : A→Finset (Finset (Fin n)))
    (disjoint : ∀ a b, a≠b → Disjoint (copy a) (copy b))
    (B mult : ℕ) (load : ∀ a, (live.filter (a∈boundary ·)).card≤B)
    (parents : Finset (Finset (Fin n) × T))
    (valid : ∀ u∈parents, u.1∈pool ∧ u.2∈live ∧ u.1∈(boundary u.2).biUnion copy)
    {K ε : ℝ} (hK : 0≤K) (hε : 0≤ε)
    (ridge : ∀ R : Finset (Fin n), R.card=h → ((star pool R).card:ℝ)≤K*ε*n)
    (C : Finset (Fin n)) (small : C.card≤h) :
    (through Prod.fst parents C).card*(mult:ℝ) ≤
      (K*B*mult)*ε*(n:ℝ)^(h+1-C.card) := by
  classical
  let pieces (f : Finset (Fin n)) := live.filter fun t => f∈(boundary t).biUnion copy
  have count := rows_through parents Prod.fst pool id pieces id (fun _ _ _ _ eq => eq)
    (fun u hu => ⟨(valid u hu).1,Finset.mem_filter.mpr (valid u hu).2,Finset.Subset.refl _⟩)
    (fun f _ => Nat.cast_le (α := ℝ).mpr (piece_sharing live boundary copy disjoint B load f)) C
  have cap := mul_le_mul_of_nonneg_right (below_ridge pool rank (mul_nonneg hK hε) ridge C small) (Nat.cast_nonneg B)
  apply (mul_le_mul_of_nonneg_right (count.trans cap) (Nat.cast_nonneg mult)).trans_eq
  ring

open Template.Signed

/-- Absolute signed multiplicity of rows containing a physical query. -/
def signedDegree (U : Finset V) (h : ℕ) (z : Weights V) (C : Finset V) : ℕ :=
  ∑ I ∈ star (U.powersetCard h) C, (z I).natAbs

/-- Contribution classified as old when the signed record was placed. -/
def signedOldDegree (U W : Finset V) (k : ℕ) (z : Weights V) (C : Finset V) : ℕ :=
  ∑ B ∈ (U.powersetCard k).filter (fun B => C ⊆ B \ W), (z B).natAbs

/-- Count old-only signed multiplicities using a prescribed family of lower records
using their parent witnesses. This removes any separate bounded-address
assumption for the signed rows. X consists of identity records and is charged
separately. The extension bound e is n below the top rank and O(ε n) at the top. -/
theorem signed_old_charge_on {h p : ℕ} (lowerTypes : Finset (Finset V)) (U : Finset V) (Y : Finset (Finset V))
    (privateLabels : Finset V → Finset V) (P z : Finset V → Weights V)
    (L : ℕ) (massCap : ∀ S∈Y, mass U (h+1) (z S)≤L)
    (owner : ∀ S∈Y, ∀ B, z S B≠0 → ∃ T∈lowerTypes, T⊆S ∧ ∃ I∈U.powersetCard p,
      P T I≠0 ∧ B \ privateLabels S ⊆ I)
    (e : ℝ) (exts : ∀ T∈lowerTypes, ((star Y T).card:ℝ) ≤ e) (C : Finset V) :
    ((∑ S ∈ Y, signedOldDegree U (privateLabels S) (h+1) (z S) C):ℝ) ≤
      (∑ T ∈ lowerTypes, (signedDegree U p (P T) C:ℝ))*e*L := by
  classical
  let d (S : Finset V) := signedOldDegree U (privateLabels S) (h+1) (z S) C
  let sites := Y.filter fun S => d S ≠ 0
  let prior (T : Finset V) := (star (U.powersetCard p) C).filter fun I => P T I ≠ 0
  let touched := (lowerTypes).filter fun T => (prior T).Nonempty
  have witness : sites ⊆ touched.biUnion (star Y) := by
    intro S hs
    obtain ⟨mem,nz⟩ := Finset.mem_filter.mp hs
    obtain ⟨B,good,term⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show
      (∑ B ∈ (U.powersetCard (h+1)).filter (fun B => C ⊆ B \ privateLabels S), (z S B).natAbs) ≠ 0 from nz)
    obtain ⟨T,ht,ts,I,hi,old,support⟩ := owner S mem B (fun zero => term (by simp [zero]))
    exact Finset.mem_biUnion.mpr ⟨T,Finset.mem_filter.mpr ⟨ht,
      I,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hi,(Finset.mem_filter.mp good).2.trans support⟩,old⟩⟩,
      Finset.mem_filter.mpr ⟨mem,ts⟩⟩
  have siteCap : ∀ S∈sites, d S ≤ L := by
    intro S hs
    have mem := (Finset.mem_filter.mp hs).1
    have cap := massCap S mem
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (by intros; exact Nat.zero_le _)).trans cap
  have cost : (∑ S∈Y, d S) ≤ sites.card*L := by
    calc
      _ = ∑ S∈sites, d S := (Finset.sum_subset (Finset.filter_subset ..) (by
        intro S mem out
        simpa [sites,mem] using out)).symm
      _ ≤ _ := by simpa using Finset.sum_le_sum siteCap
  have bound := Nat.cast_le (α := ℝ).mpr ((Finset.card_le_card witness).trans Finset.card_biUnion_le)
  push_cast at bound
  have count : (sites.card:ℝ) ≤ touched.card*e := bound.trans (by
    simpa using Finset.sum_le_sum (fun T (ht : T ∈ touched) => exts T (Finset.mem_filter.mp ht).1))
  have rows : touched.card ≤ ∑ T∈lowerTypes, signedDegree U p (P T) C := by
    rw [Finset.card_eq_sum_ones]
    apply le_trans (Finset.sum_le_sum (g := fun T => signedDegree U p (P T) C) ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (by intros; exact Nat.zero_le _))
    intro T ht
    obtain ⟨I,hi⟩ := (Finset.mem_filter.mp ht).2
    obtain ⟨hs,nz⟩ := Finset.mem_filter.mp hi
    exact (Int.natAbs_pos.mpr nz).trans_le (Finset.single_le_sum (f := fun J => (P T J).natAbs) (fun _ _ => Nat.zero_le _) hs)
  by_cases he : 0≤e
  · have total := Nat.cast_le (α := ℝ).mpr cost
    have deg := Nat.cast_le (α := ℝ).mpr rows
    push_cast at total deg
    exact total.trans (mul_le_mul_of_nonneg_right (count.trans (mul_le_mul_of_nonneg_right deg he)) (Nat.cast_nonneg _))
  · have empty : lowerTypes = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun T ht =>
      he ((Nat.cast_nonneg _).trans (exts T ht))
    rw [empty,Finset.sum_empty,zero_mul,zero_mul]
    have none : touched = ∅ := by simp [touched,empty]
    have noSite : sites = ∅ := by simpa [none,Finset.subset_empty] using witness
    rw [noSite,Finset.card_empty,zero_mul] at cost
    exact_mod_cast cost

theorem signed_old_charge_at {n h p : ℕ} (U : Finset (Fin n)) (Y : Finset (Finset (Fin n)))
    (privateLabels : Finset (Fin n) → Finset (Fin n)) (P z : Finset (Fin n) → Weights (Fin n))
    (L : ℕ) (massCap : ∀ S∈Y, mass U (h+1) (z S)≤L)
    (owner : ∀ S∈Y, ∀ B, z S B≠0 → ∃ T∈S.powersetCard p, ∃ I∈U.powersetCard p,
      P T I≠0 ∧ B \ privateLabels S ⊆ I)
    (e : ℝ) (exts : ∀ T∈ordinary n p, ((star Y T).card:ℝ) ≤ e) (C : Finset (Fin n)) :
    ((∑ S ∈ Y, signedOldDegree U (privateLabels S) (h+1) (z S) C):ℝ) ≤
      (∑ T ∈ ordinary n p, (signedDegree U p (P T) C:ℝ))*e*L :=
  signed_old_charge_on (ordinary n p) U Y privateLabels P z L massCap
    (fun S hs B nz=>by
      obtain ⟨T,ht,I,hi,nonzero,inc⟩ := owner S hs B nz
      exact ⟨T,mem_ordinary.mpr (Finset.mem_powersetCard.mp ht).2,(Finset.mem_powersetCard.mp ht).1,I,hi,nonzero,inc⟩) e exts C

theorem signed_old_charge {n h : ℕ} (U : Finset (Fin n)) (Y : Finset (Finset (Fin n)))
    (privateLabels : Finset (Fin n) → Finset (Fin n)) (P z : Finset (Fin n) → Weights (Fin n))
    (L : ℕ) (massCap : ∀ S∈Y, mass U (h+1) (z S)≤L)
    (owner : ∀ S∈Y, ∀ B, z S B≠0 → ∃ T∈S.powersetCard h, ∃ I∈U.powersetCard h,
      P T I≠0 ∧ B \ privateLabels S ⊆ I)
    (e : ℝ) (exts : ∀ T∈ordinary n h, ((star Y T).card:ℝ) ≤ e) (C : Finset (Fin n)) :
    ((∑ S ∈ Y, signedOldDegree U (privateLabels S) (h+1) (z S) C):ℝ) ≤
      (∑ T ∈ ordinary n h, (signedDegree U h (P T) C:ℝ))*e*L :=
  signed_old_charge_at U Y privateLabels P z L massCap owner e exts C

theorem signed_old_source {n h : ℕ} (U : Finset (Fin n)) (X Y : Finset (Finset (Fin n)))
    (privateLabels : Finset (Fin n) → Finset (Fin n)) (P z : Finset (Fin n) → Weights (Fin n))
    (L : ℕ) (record : ∀ S∈Y, RecordAt U X privateLabels L P S (z S))
    (fresh : Disjoint X Y) (rank : Y ⊆ ordinary n (h+1))
    (e : ℝ) (exts : ∀ T∈ordinary n h, ((star Y T).card:ℝ) ≤ e) (C : Finset (Fin n)) :
    ((∑ S ∈ Y, signedOldDegree U (privateLabels S) (h+1) (z S) C):ℝ) ≤
      (∑ T ∈ ordinary n h, (signedDegree U h (P T) C:ℝ))*e*L := by
  apply signed_old_charge U Y privateLabels P z L _ _ e exts C
  · intro S hs
    simpa only [mem_ordinary.mp (rank hs)] using (record S hs).weight
  · intro S hs B nz
    have valid := ((record S hs).parent (fun hX => Finset.disjoint_left.mp fresh hX hs) B nz).2
    simpa only [mem_ordinary.mp (rank hs),Nat.add_sub_cancel] using valid

/-- The finite power bound for the old-only signed incidence load. It also
covers a full-sized lower query, for which the old-only term of a fresh
record vanishes. Include the identity contribution using `identity_source`
or the sparse `below_ridge` at the last rank. -/
theorem signed_old_charge_scaled_on {n h : ℕ} (lowerTypes : Finset (Finset V)) (U : Finset V) (Y : Finset (Finset V))
    (W : Finset V → Finset V) (P z : Finset V → Weights V)
    (L : ℕ) (massCap : ∀ S∈Y, mass U (h+1) (z S)≤L)
    (owner : ∀ S∈Y, ∀ B, z S B≠0 → ∃ T∈lowerTypes, T⊆S ∧ ∃ I∈U.powersetCard h,
      P T I≠0 ∧ B \ W S ⊆ I) {α η K : ℝ} (hα : 0≤α) (hη : 0≤η) (hK : 0≤K)
    (exts : ∀ T∈lowerTypes, ((star Y T).card:ℝ) ≤ α*η*n)
    (degree : ∀ C : Finset V, C.card≤h →
      (∑ T∈lowerTypes, (signedDegree U h (P T) C:ℝ)) ≤ K*(n:ℝ)^(h-C.card))
    (C : Finset V) :
    ((∑ S∈Y, signedOldDegree U (W S) (h+1) (z S) C):ℝ) ≤ (K*α*L)*η*(n:ℝ)^(h+1-C.card) := by
  have charge := signed_old_charge_on lowerTypes U Y W P z L massCap owner _ exts C
  by_cases small : C.card≤h
  · apply charge.trans
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (degree C small)
      (mul_nonneg (mul_nonneg hα hη) (Nat.cast_nonneg n))) (Nat.cast_nonneg L)).trans_eq
    rw [show h+1-C.card=(h-C.card)+1 by omega,pow_succ]
    ring
  · have empty : star (U.powersetCard h) C = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro I hi
      obtain ⟨hI,ci⟩ := Finset.mem_filter.mp hi
      exact small ((Finset.card_le_card ci).trans_eq (Finset.mem_powersetCard.mp hI).2)
    simp only [signedDegree,empty,Finset.sum_empty,Nat.cast_zero,Finset.sum_const_zero,zero_mul] at charge
    exact charge.trans (by positivity)

theorem signed_old_charge_scaled {n h : ℕ} (U : Finset (Fin n)) (Y : Finset (Finset (Fin n)))
    (W : Finset (Fin n) → Finset (Fin n)) (P z : Finset (Fin n) → Weights (Fin n))
    (L : ℕ) (massCap : ∀ S∈Y, mass U (h+1) (z S)≤L)
    (owner : ∀ S∈Y, ∀ B, z S B≠0 → ∃ T∈S.powersetCard h, ∃ I∈U.powersetCard h,
      P T I≠0 ∧ B \ W S ⊆ I) {α η K : ℝ} (hα : 0≤α) (hη : 0≤η) (hK : 0≤K)
    (exts : ∀ T∈ordinary n h, ((star Y T).card:ℝ) ≤ α*η*n)
    (degree : ∀ C : Finset (Fin n), C.card≤h →
      (∑ T∈ordinary n h, (signedDegree U h (P T) C:ℝ)) ≤ K*(n:ℝ)^(h-C.card))
    (C : Finset (Fin n)) :
    ((∑ S∈Y, signedOldDegree U (W S) (h+1) (z S) C):ℝ) ≤ (K*α*L)*η*(n:ℝ)^(h+1-C.card) :=
  signed_old_charge_scaled_on (ordinary n h) U Y W P z L massCap
    (fun S hs B nz=>by
      obtain ⟨T,ht,I,hi,nonzero,inc⟩ := owner S hs B nz
      exact ⟨T,mem_ordinary.mpr (Finset.mem_powersetCard.mp ht).2,(Finset.mem_powersetCard.mp ht).1,I,hi,nonzero,inc⟩)
    hα hη hK exts degree C

theorem signed_old_source_scaled {n h : ℕ} (U : Finset (Fin n)) (X Y : Finset (Finset (Fin n)))
    (W : Finset (Fin n) → Finset (Fin n)) (P z : Finset (Fin n) → Weights (Fin n))
    (L : ℕ) (record : ∀ S∈Y, RecordAt U X W L P S (z S)) (fresh : Disjoint X Y)
    (rank : Y ⊆ ordinary n (h+1)) {α η K : ℝ} (hα : 0≤α) (hη : 0≤η) (hK : 0≤K)
    (exts : ∀ T∈ordinary n h, ((star Y T).card:ℝ) ≤ α*η*n)
    (degree : ∀ C : Finset (Fin n), C.card≤h →
      (∑ T∈ordinary n h, (signedDegree U h (P T) C:ℝ)) ≤ K*(n:ℝ)^(h-C.card))
    (C : Finset (Fin n)) :
    ((∑ S∈Y, signedOldDegree U (W S) (h+1) (z S) C):ℝ) ≤ (K*α*L)*η*(n:ℝ)^(h+1-C.card) := by
  apply signed_old_charge_scaled U Y W P z L _ _ hα hη hK exts degree C
  · intro S hs
    simpa only [mem_ordinary.mp (rank hs)] using (record S hs).weight
  · intro S hs B nz
    have valid := ((record S hs).parent (fun hX => Finset.disjoint_left.mp fresh hX hs) B nz).2
    simpa only [mem_ordinary.mp (rank hs),Nat.add_sub_cancel] using valid

/-- Direct application to the dynamic placement invariant for mixed identity
and generated filling rows. Bounds depend on the current lower support and
the fixed abstract extension family; this has no elapsed-time parameter. -/
theorem loads_before_ordinary_level {n h g Q labels width n₀ : ℕ} {J E : Type*} [DecidableEq E] [Fintype J]
    (fixed : Finset (Finset (Fin n))) (lower : Finset I) (lowerFace : I→Finset (Fin n))
    (extensions : I→Finset T) (D : IncidenceMap E (Finset (Fin n) ⊕ (I×T)) J (Fin n))
    (parent : D.parentFace = Sum.elim id (lowerFace ∘ Prod.fst))
    {parents : Finset (Finset (Fin n) ⊕ (I×T))} (live : parents⊆fixed.disjSum (parentRows lower extensions))
    {B : ℕ→ℝ} {η δ₀ ε₀ H K A L : ℝ} (hK : 0≤K) (hL : 0≤L) (hη : 0≤η)
    (cal : PlacementCalibration (h+1) Q labels width ((H+K*L)*Fintype.card J) A B δ₀ ε₀ n₀)
    {kept discarded : Finset E} {dropped : Finset (Finset (Fin n) ⊕ (I×T))}
    (before : Prefix D {S | S ⊆ Finset.univ ∧ S.card≤g}
      (fun S => B S.card*η*(n:ℝ)^(h+1-S.card)/2) width parents kept)
    (hn : n₀≤n) (scale : 1≤η ∨ (g<h+1 ∧ 1≤η*n))
    (rank : ∀ i∈lower, (lowerFace i).card=h)
    (degree : ∀ C : Finset (Fin n), C.card≤h → ((through lowerFace lower C).card:ℝ) ≤ K*(n:ℝ)^(h-C.card))
    (exts : ∀ i∈lower, ((extensions i).card:ℝ) ≤ L*η*n)
    (ident : ∀ C : Finset (Fin n), C.card≤g → ((through id fixed C).card:ℝ) ≤ H*η*(n:ℝ)^(h+1-C.card))
    (C : Finset (Fin n)) (small : C.card≤g) :
    ((through D.face (retained D kept discarded dropped) C).card:ℝ) ≤ B C.card*η*(n:ℝ)^(h+1-C.card) := by
  apply loads_before_placement D Finset.univ cal discarded dropped before hn hη scale _ C (Finset.subset_univ _) small
  intro S _ sg
  rw [parent]
  exact level_source fixed lower lowerFace extensions parents live (Fintype.card J) hK hL hη rank degree exts S (ident S sg)

end DesignThresholds.Replacement
