module

public import DesignThresholds.PartiteAbsorberSite

@[expose] public section

/-! Simultaneous sparse placement and reissue of the two physical
decomposition states attached to every abstract candidate. -/
noncomputable section
namespace DesignThresholds.PartiteLift
open Finset Replacement PartiteAbsorber Template.Copies Template.Signed
open scoped Classical
variable {q n h b p : ℕ}

def ground (J : Finset (Physical q n)) := J.biUnion id

structure AbsCalibration (q h p b labels : ℕ) (K a : ℝ) (B : ℕ→ℝ) (δ₀ ε₀ : ℝ) (n₀ : ℕ) : Prop where
  placement : PlacementCalibration (h+1) (b*2^(h+1)) labels b (K*b) a B δ₀ ε₀ n₀
  pattern : ∀n≥n₀,∀J : Finset (Physical q n),J.card≤p → J⊆partite q n (h+1) →
    Robust.Balanced q (h+1) n (fun e=>if e∈J then 1 else 0) →
    ∃N,(ground J).card+N≤labels ∧ Nonempty (ColoredRooted (ground J) J (h+1) N b)

theorem absorber_constants (q h p : ℕ) (rq : h+1<q) (K a : ℝ) (kp : 0≤K) (ap : 0≤a) :
    ∃ b labels,∃L : ℕ→ℝ,∃δ₀>0,∃ε₀>0,∃n₀,AbsCalibration q h p b labels K a L δ₀ ε₀ n₀ := by
  let s := p*(h+1)
  obtain ⟨N,b,patterns⟩ := bounded_pattern q (h+1) s (by omega) rq
  obtain ⟨L,δ₀,dp,ε₀,ep,n₀,cal⟩ := choose_placement_constants (h+1) (b*2^(h+1)) (s+N) b (K*b) a (mul_nonneg kp (Nat.cast_nonneg _)) ap
  refine ⟨b,s+N,L,δ₀,dp,ε₀,ep,max n₀ (s+1),⟨{cal with large := fun n big=>cal.large n ((le_max_left ..).trans big)},?_⟩⟩
  intro n large J short rank balance
  have size : (ground J).card ≤ s := (card_biUnion_le_card_mul J id (h+1) (fun e he=>(mem_partite.mp (rank he)).1.le)).trans (Nat.mul_le_mul_right _ short)
  have room : s<n := (le_max_right ..).trans large
  have pool : J⊆(ground J).powersetCard (h+1) := fun e he=>mem_powersetCard.mpr ⟨subset_biUnion_of_mem id he,(mem_partite.mp (rank he)).1⟩
  obtain ⟨w,ws,temp⟩ := patterns n (ground J) J size (size.trans_lt room) pool rank balance
  exact ⟨w,Nat.add_le_add size ws,temp⟩

structure AbsStage (h b : ℕ) (G : Set (Physical q n)) (ban sites : Finset (Physical q n)) (J : CopiesMap q n)
    (L : ℕ→ℝ) (ε : ℝ) (d : Physical q n→AbsData q n) : Prop where
  records : ∀S∈sites,AbsValid h b G ban (J S) (d S)
  disjoint : ∀S∈sites,∀T∈sites,S≠T → Disjoint (d S).extra (d T).extra
  budget : ∀C : Physical q n,C.card≤h →
    (variableDegree univ (h+1) sites (fun S=>indicator (d S).extra) (fun S=>(d S).fresh) C:ℝ)≤L C.card*ε*(n:ℝ)^(h+1-C.card)/2+b

theorem AbsStage.load {G : Set (Physical q n)} {ban sites : Finset (Physical q n)} {J : CopiesMap q n}
    {labels n₀} {L : ℕ→ℝ} {ε δ₀ ε₀ K a : ℝ} {d : Physical q n→AbsData q n}
    (st : AbsStage h b G ban sites J L ε d) (cal : AbsCalibration q h p b labels K a L δ₀ ε₀ n₀)
    (hn : n₀≤n) (scale : 1≤ε*n) (ep : 0≤ε)
    (charge : ∀C : Physical q n,C.card≤h → (∑S∈sites,(degree (J S) C:ℝ))≤K*ε*(n:ℝ)^(h+1-C.card))
    (C : Physical q n) (small : C.card≤h) :
    ((through Sigma.fst (copyOccurrences h sites (fun S=>(d S).extra)) C).card:ℝ)≤L C.card*ε*(n:ℝ)^(h+1-C.card) := by
  have old := ((sum_le_sum (fun S hs=>Nat.cast_le (α:=ℝ).mpr ((st.records S hs).charge C))).trans_eq (by simp only [Nat.cast_mul,←sum_mul])).trans
    (mul_le_mul_of_nonneg_right (charge C small) (Nat.cast_nonneg b))
  have source := mul_le_mul_of_nonneg_right (cal.placement.covers C.card) (mul_nonneg ep (pow_nonneg (Nat.cast_nonneg n) (h+1-C.card)))
  have one : 1≤ε*(n:ℝ)^(h+1-C.card) := by
    apply scale.trans (mul_le_mul_of_nonneg_left _ ep)
    simpa using pow_le_pow_right₀ (a:=(n:ℝ)) (by exact_mod_cast (cal.placement.large n hn).1) (show 1≤h+1-C.card by omega)
  have width := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) b) one
  have previous := st.budget C small
  rw [copyOccurrences,degree_levelOccurrences _ _ _ _ _ (empty_subset _),split_signedDegree _ _ _ _ (fun S=>(d S).fresh)]
  simp only [degree,filter_empty,card_empty,zero_add,Nat.cast_add,Nat.cast_sum] at *
  linarith only [old,source,width,previous]

theorem absorber_refill (G : Set (Physical q n)) (forbidden sites seed : Finset (Physical q n)) (inc : seed⊆sites)
    (J : CopiesMap q n) {labels n₀ : ℕ} {L : ℕ→ℝ} {K a ε δ δ₀ ε₀ : ℝ}
    (cal : AbsCalibration q h p b labels K a L δ₀ ε₀ n₀)
    (rq : h+1<q) (hn : n₀≤n) (dp : δ≤δ₀) (ep : 0<ε) (small : ε≤ε₀) (scale : 1≤ε*n) (ap : 0≤a)
    (host : LowerHost q (h+1) n δ G) (ban : ∀T∈G,T.card=h → (degree forbidden T:ℝ)≤(δ+a*ε)*n)
    (pieces : ∀S∈sites,(J S).card≤p ∧ J S⊆partite q n (h+1) ∧
      Robust.Balanced q (h+1) n (fun e=>if e∈J S then 1 else 0) ∧ (∀e∈J S,Robust.GoodFace G e))
    (charge : ∀C : Physical q n,C.card≤h → (∑S∈sites,(degree (J S) C:ℝ))≤K*ε*(n:ℝ)^(h+1-C.card))
    (saved : Physical q n→AbsData q n) (stage : AbsStage h b G forbidden seed J L ε saved) :
    ∃d,AbsStage h b G forbidden sites J L ε d ∧ ∀S∈seed,d S=saved S := by
  have fill (R : Finset (Physical q n)) (inside : R⊆sites\seed) :
      ∃d,AbsStage h b G forbidden (seed∪R) J L ε d ∧ ∀S∈seed,d S=saved S := by
    induction R using Finset.induction_on with
    | empty => rw [union_empty];exact ⟨saved,stage,fun _ _=>rfl⟩
    | @insert S R absent ih =>
      have rem := (subset_insert S R).trans inside
      obtain ⟨allowed,noSeed⟩ := mem_sdiff.mp (inside (mem_insert_self ..))
      obtain ⟨d,st,same⟩ := ih rem
      let H := seed∪R
      have sub : H⊆sites := union_subset inc (rem.trans sdiff_subset)
      have no : S∉H := fun ht=>(mem_union.mp ht).elim noSeed absent
      let current := copyOccurrences h H (fun T=>(d T).extra)
      have cap := st.load cal hn scale ep.le (fun C len=>(sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>Nat.cast_nonneg _)).trans (charge C len))
      obtain ⟨size,legal,bal,clean⟩ := pieces S allowed
      obtain ⟨N,room,⟨c⟩⟩ := cal.pattern n hn (J S) size legal bal
      have pool : J S⊆(ground (J S)).powersetCard (h+1) := fun e he=>mem_powersetCard.mpr ⟨subset_biUnion_of_mem id he,(mem_partite.mp (legal he)).1⟩
      obtain ⟨v,row,apart,avoid,safe⟩ := make_absorber (J S) _ c pool G Sigma.fst current forbidden cal.placement rq hn ep small dp ap room host clean
        ban (fun e he=>(mem_powersetCard.mp (mem_sigma.mp he).1).2) cap
      rw [union_insert]
      have dis (T) (ht:T∈H) : Disjoint v.extra (d T).extra := disjoint_left.mpr (fun e he ht'=>avoid e he (copyOccurs H (fun T=>(d T).extra) ht ht' (mem_partite.mp (row.rank he)).1))
      refine ⟨Function.update d S v,⟨?_,?_,?_⟩,?_⟩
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
      · have upd {β : Type} (f : AbsData q n→β) : (fun T=>f (Function.update d S v T))=Function.update (fun T=>f (d T)) S (f v) := by
          funext T;by_cases eq : T=S
          · subst T;rw [Function.update_self,Function.update_self]
          · rw [Function.update_of_ne eq,Function.update_of_ne eq]
        rw [upd (fun x=>indicator x.extra),upd AbsData.fresh]
        apply variable_invariant_step (F:=v.fresh) no (fixed:=∅) (empty_subset _) _ _ _ ((family_mass _ row.rank).le.trans row.size.1) apart _ st.budget
        intro e nz T ts len var
        exact safe e (by by_contra hm;simp [indicator,hm] at nz) T ts len var
      · intro T ht
        have ne : T≠S := fun eq=>noSeed (eq ▸ ht)
        exact (Function.update_of_ne ne ..).trans (same T ht)
  obtain ⟨d,st,same⟩ := fill (sites\seed) Subset.rfl
  rw [union_sdiff_of_subset inc] at st
  exact ⟨d,st,same⟩

theorem AbsStage.retain {G H : Set (Physical q n)} {ban ban' sites seed : Finset (Physical q n)} {J J' : CopiesMap q n}
    {L : ℕ→ℝ} {ε : ℝ} {d : Physical q n→AbsData q n} (st : AbsStage h b G ban sites J L ε d)
    (subset : seed⊆sites) (same : ∀S∈seed,J' S=J S) (clean : ∀S∈seed,∀e∈(d S).extra,Robust.GoodFace H e ∧ e∉ban') :
    AbsStage h b H ban' seed J' L ε d := by
  refine ⟨?_,(fun S hs T ht=>st.disjoint S (subset hs) T (subset ht)),fun C small=>
    (Nat.cast_le.mpr (variableDegree_mono univ (h+1) subset (fun S=>indicator (d S).extra) (fun S=>(d S).fresh) C)).trans (st.budget C small)⟩
  intro S hs
  rw [same S hs]
  exact {st.records S (subset hs) with safe := clean S hs}

end DesignThresholds.PartiteLift
