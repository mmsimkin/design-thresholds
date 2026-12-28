module

public import DesignThresholds.PartiteCopySite

@[expose] public section

/-! Simultaneous partite top-rank copy placement, with the full degree and
half-budget estimates at every prefix and exact preservation of survivors. -/
noncomputable section
namespace DesignThresholds.PartiteLift
open Finset Replacement Template.Copies Template.Signed
open scoped Classical
variable {q n h : ℕ}

theorem family_mass (J : Finset (Physical q n)) (rank : J⊆partite q n (h+1)) :
    Template.Signed.mass univ (h+1) (indicator J)=J.card := by
  have all : J⊆univ.powersetCard (h+1) := fun e he=>mem_powersetCard.mpr ⟨subset_univ _,(mem_partite.mp (rank he)).1⟩
  simp only [Template.Signed.mass,indicator,apply_ite Int.natAbs,Int.natAbs_one,Int.natAbs_zero,←sum_filter,sum_const,smul_eq_mul,mul_one]
  exact congrArg card (by ext e;simp only [mem_filter];exact and_iff_right_of_imp (fun h=>all h))

structure CopyStage (P : RecordMap q n) (G : Set (Physical q n)) (ban sites : Finset (Physical q n))
    (h w : ℕ) (L : ℕ→ℝ) (ε : ℝ) (z : RecordMap q n) (J : CopiesMap q n) (F : Grounds q n) : Prop where
  records : ∀S∈sites,CopyRecord P S G ban h w (z S) (J S) (F S)
  disjoint : ∀S∈sites,∀T∈sites,S≠T → Disjoint (J S) (J T)
  budget : ∀C : Physical q n,C.card≤h →
    (variableDegree univ (h+1) sites (fun S=>indicator (J S)) F C:ℝ)≤L C.card*ε*(n:ℝ)^(h+1-C.card)/2+w

def copyOccurrences (h : ℕ) (sites : Finset (Physical q n)) (J : CopiesMap q n) :=
  levelOccurrences univ (h+1) ∅ sites (fun S=>indicator (J S))

theorem copyOccurs (sites : Finset (Physical q n)) (J : CopiesMap q n) {S : Physical q n} (inS:S∈sites)
    {e : Physical q n} (present:e∈J S) (rank:e.card=h+1) : e∈(copyOccurrences h sites J).image Sigma.fst := by
  have pos := single_le_sum (f:=fun T=>(indicator (J T) e).natAbs) (fun _ _=>Nat.zero_le _) inS
  refine mem_image.mpr ⟨⟨e,0⟩,mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,rank⟩,mem_range.mpr ?_⟩,rfl⟩
  simpa only [notMem_empty,ite_false,zero_add,indicator,ite_eq_left present,Int.natAbs_one] using! pos

theorem CopyStage.load {P z : RecordMap q n} {G : Set (Physical q n)} {ban sites : Finset (Physical q n)}
    {w n₀} {L : ℕ→ℝ} {ε δ₀ ε₀ K α a : ℝ} {J : CopiesMap q n} {F : Grounds q n}
    (st : CopyStage P G ban sites h w L ε z J F) {labels Q : ℕ}
    (cal : PlacementCalibration (h+1) Q labels w (K*α*w) a L δ₀ ε₀ n₀)
    (hn : n₀≤n) (scale : 1≤ε*n) (Kp : 0≤K) (ap : 0≤α) (ep : 0≤ε)
    (exts : ∀T∈partite q n h,((star sites T).card:ℝ)≤α*ε*n)
    (below : ∀C : Physical q n,C.card≤h → (∑T∈partite q n h,(signedDegree univ h (P T) C:ℝ))≤K*(n:ℝ)^(h-C.card))
    (C : Physical q n) (small : C.card≤h) :
    ((through Sigma.fst (copyOccurrences h sites J) C).card:ℝ)≤L C.card*ε*(n:ℝ)^(h+1-C.card) := by
  have old := signed_old_charge_scaled_on (partite q n h) univ sites F (fun T=>P T) (fun S=>indicator (J S)) w
    (fun S hs=>(family_mass _ (st.records S hs).rank).le.trans (st.records S hs).short)
    (fun S hs e nonzero=>by
      have mem : e∈J S := by by_contra no;simp [indicator,no] at nonzero
      obtain ⟨T,ht,sub,b,hb,size,owned⟩ := (st.records S hs).parent e mem
      exact ⟨T,ht,sub,b,mem_powersetCard.mpr ⟨subset_univ _,size⟩,Finsupp.mem_support_iff.mp hb,owned⟩) ap ep Kp exts below C
  have source := mul_le_mul_of_nonneg_right (cal.covers C.card) (mul_nonneg ep (pow_nonneg (Nat.cast_nonneg n) (h+1-C.card)))
  have one : 1≤ε*(n:ℝ)^(h+1-C.card) := by
    apply scale.trans (mul_le_mul_of_nonneg_left _ ep)
    simpa using pow_le_pow_right₀ (a:=(n:ℝ)) (by exact_mod_cast (cal.large n hn).1) (show 1≤h+1-C.card by omega)
  have width := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) w) one
  have varCap :=  st.budget C small
  rw [copyOccurrences,degree_levelOccurrences _ _ _ _ _ (empty_subset _),split_signedDegree _ _ _ _ F]
  simp only [degree,filter_empty,card_empty,zero_add,Nat.cast_add,Nat.cast_sum] at *
  linarith only [old,source,width,varCap]


theorem copy_refill {M : ℕ} (P : RecordMap q n) (G : Set (Physical q n)) (prev : Prior h M P G)
    (forbidden sites seed : Finset (Physical q n)) (partSeed : seed⊆sites) (legal : sites⊆partite q n (h+1))
    {n₀ : ℕ} {L : ℕ→ℝ} {K α a ε δ δ₀ ε₀ : ℝ}
    (cal : PlacementCalibration (h+1) (topTests q h M) (topLabels q h M) (topWidth q h M) (K*α*topWidth q h M) a L δ₀ ε₀ n₀)
    (rq : h+1<q) (hn : n₀≤n) (dp : δ≤δ₀) (ep : 0<ε) (small : ε≤ε₀) (scale : 1≤ε*n) (kp : 0≤K) (ap : 0≤α) (nonneg : 0≤a)
    (host : LowerHost q (h+1) n δ G) (ban : ∀T∈G,T.card=h → (degree forbidden T:ℝ)≤(δ+a*ε)*n)
    (exts : ∀T∈partite q n h,((star sites T).card:ℝ)≤α*ε*n)
    (below : ∀C : Physical q n,C.card≤h → (∑T∈partite q n h,(signedDegree univ h (P T) C:ℝ))≤K*(n:ℝ)^(h-C.card))
    (saved : RecordMap q n) (packs : CopiesMap q n) (was : Grounds q n)
    (stage : CopyStage P G forbidden seed h (topWidth q h M) L ε saved packs was) :
    ∃z J F,CopyStage P G forbidden sites h (topWidth q h M) L ε z J F ∧
      ∀S∈seed,z S=saved S ∧ J S=packs S ∧ F S=was S := by
  let Stable (z : RecordMap q n) (J : CopiesMap q n) (F : Grounds q n) := ∀S∈seed,z S=saved S ∧ J S=packs S ∧ F S=was S
  have fill (R : Finset (Physical q n)) (inside : R⊆sites\seed) :
      ∃z J F,CopyStage P G forbidden (seed∪R) h (topWidth q h M) L ε z J F ∧ Stable z J F := by
    induction R using Finset.induction_on with
    | empty => rw [union_empty];exact ⟨saved,packs,was,stage,fun _ _=>⟨rfl,rfl,rfl⟩⟩
    | @insert S R abs ih =>
      have rem := (subset_insert S R).trans inside
      obtain ⟨allowed,noSeed⟩ := mem_sdiff.mp (inside (mem_insert_self ..))
      obtain ⟨z,J,F,st,stable⟩ := ih rem
      let H := seed∪R
      have sub : H⊆sites := union_subset partSeed (rem.trans sdiff_subset)
      have no : S∉H := fun ht=>(mem_union.mp ht).elim noSeed abs
      let current := copyOccurrences h H J
      have cap := st.load cal hn scale kp ap ep.le (fun T ht=>
        (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sub))).trans (exts T ht)) below
      obtain ⟨v,faces,fr,row,apart,avoid,safe⟩ := make_copy P G prev S (legal allowed) Sigma.fst current forbidden cal rq hn ep small dp nonneg
        host ban (fun e he=>(mem_powersetCard.mp (mem_sigma.mp he).1).2) cap
      rw [union_insert]
      have dis (T) (ht:T∈H) : Disjoint faces (J T) := disjoint_left.mpr (fun e he ht'=>avoid e he (copyOccurs H J ht ht' (mem_partite.mp (row.rank he)).1))
      refine ⟨Function.update z S v,Function.update J S faces,Function.update F S fr,⟨?_,?_,?_⟩,?_⟩
      · intro T ht
        obtain eq|mem := mem_insert.mp ht
        · subst T;simp only [Function.update_self];exact row
        · simpa only [Function.update_of_ne (show T≠S from fun eq=>no (eq ▸ mem))] using st.records T mem
      · intro T ht U hu ne
        obtain eq|mem := mem_insert.mp ht
        · subst T
          have older := mem_of_mem_insert_of_ne hu ne.symm
          simpa only [Function.update_self,Function.update_of_ne ne.symm] using dis U older
        · have nT : T≠S := fun eq=>no (eq ▸ mem)
          obtain eq|older := mem_insert.mp hu
          · subst U;simpa only [Function.update_self,Function.update_of_ne nT] using (dis T mem).symm
          · simpa only [Function.update_of_ne nT,Function.update_of_ne (show U≠S from fun eq=>no (eq ▸ older))] using st.disjoint T mem U older ne
      · have upd : (fun T=>indicator (Function.update J S faces T))=Function.update (fun T=>indicator (J T)) S (indicator faces) := by
          funext T;by_cases eq : T=S
          · subst T;rw [Function.update_self,Function.update_self]
          · rw [Function.update_of_ne eq,Function.update_of_ne eq]
        rw [upd]
        apply variable_invariant_step (F:=fr) no (fixed:=∅) (empty_subset _) _ _ _ ((family_mass _ row.rank).le.trans row.short) apart _ st.budget
        intro e nz T inc sz var
        exact safe e (by by_contra hm;simp [indicator,hm] at nz) T inc sz var
      · intro T ht
        have ne : T≠S := fun eq=>noSeed (eq ▸ ht)
        simpa only [Function.update_of_ne ne] using stable T ht
  obtain ⟨z,J,F,st,stable⟩ := fill (sites\seed) Subset.rfl
  rw [union_sdiff_of_subset partSeed] at st
  exact ⟨z,J,F,st,stable⟩

theorem CopyStage.retain {P P' z : RecordMap q n} {G H : Set (Physical q n)} {ban ban' sites seed : Finset (Physical q n)}
    {w} {L : ℕ→ℝ} {ε : ℝ} {J : CopiesMap q n} {F : Grounds q n} (st : CopyStage P G ban sites h w L ε z J F)
    (subset : seed⊆sites) (rank : seed⊆partite q n (h+1))
    (same : ∀S∈seed,∀T⊆S,T.card≤h → P' T=P T) (clean : ∀S∈seed,∀e∈J S,Robust.GoodFace H e ∧ e∉ban') :
    CopyStage P' H ban' seed h w L ε z J F :=
  ⟨fun S hs=>(st.records S (subset hs)).rebase (rank hs) (same S hs) (clean S hs),
   fun S hs T ht=>st.disjoint S (subset hs) T (subset ht),
   fun C small=>(Nat.cast_le.mpr (variableDegree_mono univ (h+1) subset (fun S=>indicator (J S)) F C)).trans (st.budget C small)⟩

theorem copy_constants (q h M : ℕ) (K α a : ℝ) (kp : 0≤K) (ap : 0≤α) (nonneg : 0≤a) :
    ∃L : ℕ→ℝ, ∃δ₀>0,∃ε₀>0,∃n₀, PlacementCalibration (h+1) (topTests q h M) (topLabels q h M) (topWidth q h M)
      (K*α*topWidth q h M) a L δ₀ ε₀ n₀ :=
  choose_placement_constants _ _ _ _ _ _ (mul_nonneg (mul_nonneg kp ap) (Nat.cast_nonneg _)) nonneg

end DesignThresholds.PartiteLift
