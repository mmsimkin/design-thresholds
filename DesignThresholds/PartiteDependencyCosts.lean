module

public import DesignThresholds.PartiteBatch

@[expose] public section

/-! The number of abstract candidates touched by a physical lower-row
deletion, a physical full-face retirement, or a batch of both. -/
noncomputable section
namespace DesignThresholds.PartiteLift
open Finset Replacement Template.Copies Template.Signed
open scoped Classical
variable {q n h m : ℕ} {p : PlacementPlan q h m} {G : Set (Physical q n)} {ε : ℝ}
  {orig Y blocks X ban : Finset (Physical q n)}

def lowerHits (P : RecordMap q n) (k : ℕ) (C : Physical q n) :=
  (partite q n k).filter (fun S=>0<signedDegree univ k (P S) C)
def lowerAffected (P : RecordMap q n) (h : ℕ) (used : Finset (Physical q n)) (C : Physical q n) :=
  (range (h+1)).biUnion (fun k=>(lowerHits P k C).biUnion (star used))

theorem lower_hit {P : RecordMap q n} {C S : Physical q n} {k} :
    S∈lowerHits P k C ↔ S∈partite q n k ∧ ∃t∈(P S).support,t.card=k ∧ C⊆t := by
  rw [lowerHits,mem_filter,signedDegree]
  constructor
  · rintro ⟨hs,positive⟩
    obtain ⟨t,ht,pos⟩ := (sum_pos_iff_of_nonneg (fun t _=>Nat.zero_le ((P S t).natAbs))).mp positive
    exact ⟨hs,t,Finsupp.mem_support_iff.mpr (Int.natAbs_pos.mp pos),(mem_powersetCard.mp (mem_filter.mp ht).1).2,(mem_filter.mp ht).2⟩
  · rintro ⟨hs,t,ht,sz,sub⟩
    exact ⟨hs,(Int.natAbs_pos.mpr (Finsupp.mem_support_iff.mp ht)).trans_le (single_le_sum (f:=fun t=>(P S t).natAbs)
      (fun _ _=>Nat.zero_le _) (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,sz⟩,sub⟩))⟩

namespace LocalState
variable (s : LocalState p orig Y blocks X ban G ε)

theorem lower_cost (rq : h+1<q) (ep : 0≤ε) (used : Finset (Physical q n)) (inc : used⊆blocks) (C : Physical q n) :
    ((lowerAffected s.P h used C).card:ℝ)≤(h+1:ℕ)*p.K*q^h*ε*(n:ℝ)^(h+1-C.card) := by
  have per (k) (hk:k∈range (h+1)) :
      (((lowerHits s.P k C).biUnion (star used)).card:ℝ)≤p.K*(q:ℝ)^h*ε*(n:ℝ)^(h+1-C.card) := by
    have kh := Nat.le_of_lt_succ (mem_range.mp hk)
    by_cases small : C.card≤k
    · have cnt : (lowerHits s.P k C).card≤∑S∈partite q n k,signedDegree univ k (s.P S) C := calc
        _ = ∑ _∈lowerHits s.P k C,1 := by simp
        _ ≤ ∑S∈lowerHits s.P k C,signedDegree univ k (s.P S) C := sum_le_sum (fun S hs=>(mem_filter.mp hs).2)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _=>Nat.zero_le _)
      have cost := Template.lower_record_cost (lowerHits s.P k C) used id id (fun _ _=>False) (fun _ _ hf=>hf.elim)
        ((lowerHits s.P k C).biUnion (star used)) (fun Q hQ=>by
          obtain ⟨S,hs,sub⟩ := mem_biUnion.mp hQ
          exact ⟨(mem_filter.mp sub).1,S,hs,S,Relation.ReflTransGen.refl,(mem_filter.mp sub).2⟩)
        small kh (Nat.cast_nonneg n) ep (a:=(q:ℝ)) (by simp)
        (fun S hs=>(mem_partite.mp (lower_hit.mp hs).1).1) (fun Q hQ=>(show h≤q by omega).trans_eq (mem_partite.mp (s.geo.blocksRank (inc hQ))).1.symm)
        ((show ((lowerHits s.P k C).card:ℝ)≤∑S∈partite q n k,(signedDegree univ k (s.P S) C:ℝ) by exact_mod_cast cnt).trans (p.lower.degrees s.saved k kh C small))
        (fun T size=>(Nat.cast_le.mpr (degree_mono inc T)).trans (face_ridge s.geo.blocksRank (mul_nonneg ep (Nat.cast_nonneg n)) s.geo.ridgeBlocks T size))
      have nneg := mul_nonneg (mul_nonneg p.positive.le ep) (pow_nonneg (Nat.cast_nonneg n) (h+1-C.card))
      have power := pow_le_pow_right₀ (a:=(q:ℝ)) (by exact_mod_cast (show 0<q by omega)) (Nat.sub_le h k)
      exact cost.trans (by nlinarith only [mul_le_mul_of_nonneg_left power nneg])
    · have empty : lowerHits s.P k C=∅ := eq_empty_iff_forall_notMem.mpr fun S hs=>by
        obtain ⟨_,t,_,sz,sub⟩ := lower_hit.mp hs
        exact small ((card_le_card sub).trans_eq sz)
      simp only [empty,biUnion_empty,card_empty,Nat.cast_zero]
      have nonneg := p.positive.le
      positivity
  have upper := Nat.cast_le (α:=ℝ).mpr (card_biUnion_le (s:=range (h+1)) (t:=fun k=>(lowerHits s.P k C).biUnion (star used)))
  rw [Nat.cast_sum] at upper
  exact (upper.trans (sum_le_sum per)).trans_eq (by simp only [sum_const,card_range,nsmul_eq_mul];ring)

def allFaces (Q : Physical q n) := physicalPiece (h+1) X Y s.copies Q∪(s.absorber Q).extra
def directHits (C : Physical q n) :=
  (eligible h blocks orig X).filter (fun Q=>(star (s.allFaces Q) C).Nonempty)
def retiredHits (f : Physical q n) :=
  (eligible h blocks orig X).filter (fun Q=>f∈s.allFaces Q)

theorem direct_cost (rq : h+1<q) (large : p.N≤n) (ep : 0<ε) (scale : 1≤ε*n) (C : Physical q n) (small : C.card≤h) :
    ((s.directHits C).card:ℝ)≤(p.A*m+p.absL C.card)*ε*(n:ℝ)^(h+1-C.card) := by
  let used := eligible h blocks orig X
  let root := physicalPiece (h+1) X Y s.copies
  have count : (s.directHits C).card≤∑Q∈used,degree (s.allFaces Q) C := calc
    _ = ∑_∈s.directHits C,1 := by simp
    _ ≤ ∑Q∈s.directHits C,degree (s.allFaces Q) C := sum_le_sum fun Q hQ=>card_pos.mpr (mem_filter.mp hQ).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _=>Nat.zero_le _)
  have step (Q) : (degree (s.allFaces Q) C:ℝ)≤degree (root Q) C+(degree (s.absorber Q).extra C:ℝ) := by
    exact_mod_cast (show degree (s.allFaces Q) C≤degree (root Q) C+degree (s.absorber Q).extra C by
      simp only [allFaces,root,degree,filter_union];exact card_union_le ..)
  have cap := ((Nat.cast_le (α:=ℝ).mpr count).trans_eq (Nat.cast_sum ..)).trans (sum_le_sum (fun Q _=>step Q))
  rw [sum_add_distrib] at cap
  have est := (p.piece_bounds s.geo rq large ep scale s.inside s.actualGood s.saved s.copyState subset_union_right).2.1 C small
  exact (cap.trans (add_le_add est (s.extra_degree rq large ep scale C small))).trans_eq (by ring)

theorem retirement_cost (f : Physical q n) : (s.retiredHits f).card ≤ m+1 := by
  let use := eligible h blocks orig X
  let root := physicalPiece (h+1) X Y s.copies
  let a := use.filter (fun Q=>f∈root Q)
  let b := use.filter (fun Q=>f∈(s.absorber Q).extra)
  have cover : s.retiredHits f⊆a∪b := by
    intro Q mem
    obtain ⟨inQ,hit⟩ := mem_filter.mp mem
    exact (mem_union.mp hit).elim (fun x=>mem_union_left _ (mem_filter.mpr ⟨inQ,x⟩)) (fun x=>mem_union_right _ (mem_filter.mpr ⟨inQ,x⟩))
  have aCap : a.card ≤ m := by
    apply piece_sharing use (powersetCard (h+1)) (fragment X Y s.copies) (fragment_disjoint s.copyState subset_union_right) m _ f
    intro e
    by_cases valid : e∈partite q n (h+1)
    · exact (card_le_card (fun Q hQ=>mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hQ).1).1,(mem_powersetCard.mp (mem_filter.mp hQ).2).1⟩)).trans (s.geo.sharing e valid)
    · rw [filter_false_of_mem (fun Q hu mem=>valid (by
        have edge := Bulk.Partite.downward (s.geo.blocksRank (mem_filter.mp hu).1) (mem_powersetCard.mp mem).1
        exact (mem_powersetCard.mp mem).2 ▸ edge)),card_empty];exact Nat.zero_le _
  have bCap : b.card≤1 := by
    apply card_le_one.mpr
    intro Q hQ T hT
    by_contra ne
    exact disjoint_left.mp (s.absState.disjoint Q (mem_filter.mp hQ).1 T (mem_filter.mp hT).1 ne) (mem_filter.mp hQ).2 (mem_filter.mp hT).2
  exact (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add aCap bCap))

theorem affected_subset (drops retired : Finset (Physical q n)) :
    let use := eligible h blocks orig X
    use\s.survive drops retired⊆drops.biUnion (fun C=>lowerAffected s.P h use C∪s.directHits C)∪retired.biUnion s.retiredHits := by
  intro use Q mem
  obtain ⟨live,no⟩ := mem_sdiff.mp mem
  by_contra clear
  apply no
  refine mem_filter.mpr ⟨live,?_,?_⟩
  · intro T sub small t ht C hc inside
    have rank := Bulk.Partite.downward (s.geo.blocksRank (mem_filter.mp live).1) sub
    have sz := (typed_card ((p.lower.prior s.saved).shape _ small T rank t ht)).trans (mem_partite.mp rank).2
    exact clear (mem_union_left _ (mem_biUnion.mpr ⟨C,hc,mem_union_left _ (mem_biUnion.mpr
      ⟨T.card,mem_range.mpr (by omega),mem_biUnion.mpr ⟨T,lower_hit.mpr ⟨rank,t,ht,sz,inside⟩,mem_filter.mpr ⟨live,sub⟩⟩⟩)⟩))
  · intro f hf
    exact ⟨fun C hc inc=>clear (mem_union_left _ (mem_biUnion.mpr ⟨C,hc,mem_union_right _ (mem_filter.mpr
      ⟨live,⟨f,mem_filter.mpr ⟨hf,inc⟩⟩⟩)⟩)),fun retiredF=>clear (mem_union_right _
        (mem_biUnion.mpr ⟨f,retiredF,mem_filter.mpr ⟨live,hf⟩⟩))⟩

theorem batch_cost (drops retired : Finset (Physical q n)) (sizes : ∀C∈drops,C.card≤h)
    (rq : h+1<q) (large : p.N≤n) (ep : 0<ε) (scale : 1≤ε*n) :
    (((eligible h blocks orig X)\s.survive drops retired).card:ℝ) ≤
      (∑ C∈drops,(((h+1:ℕ)*p.K*q^h+(p.A*m+p.absL C.card))*ε*(n:ℝ)^(h+1-C.card)))+retired.card*(m+1:ℕ) := by
  let use := eligible h blocks orig X
  let low (C : Physical q n) := lowerAffected s.P h use C∪s.directHits C
  have count := (card_le_card (s.affected_subset drops retired)).trans ((card_union_le ..).trans
    (Nat.add_le_add (card_biUnion_le (s:=drops) (t:=low)) (card_biUnion_le (s:=retired) (t:=s.retiredHits))))
  have cap := Nat.cast_le (α:=ℝ).mpr count
  rw [Nat.cast_add,Nat.cast_sum,Nat.cast_sum] at cap
  apply cap.trans (add_le_add (sum_le_sum ?_) ?_)
  · intro C hc
    have split := Nat.cast_le (α:=ℝ).mpr (card_union_le (lowerAffected s.P h use C) (s.directHits C))
    rw [Nat.cast_add] at split
    exact (split.trans (add_le_add (s.lower_cost rq ep.le use (filter_subset ..) C) (s.direct_cost rq large ep scale C (sizes C hc)))).trans_eq (by ring)
  · exact (sum_le_sum (fun f (_ : f∈retired)=>Nat.cast_le (α:=ℝ).mpr (s.retirement_cost f))).trans_eq (by simp;ring)

end LocalState
end DesignThresholds.PartiteLift
