module

public import DesignThresholds.PartiteGround
public import DesignThresholds.PartiteCopyPiece
public import DesignThresholds.PartiteCopyRefill

@[expose] public section

/-! Physical pieces at the candidates of the static list. Actual available
reserve faces keep their identity rows and every other face uses its private
simple copy. -/
noncomputable section
namespace DesignThresholds.PartiteLift
open Finset Replacement Template.Copies Template.Signed
open scoped Classical
variable {q n h : ℕ}

private theorem edge_rank {a b : Physical q n} {k j} (legal : a∈partite q n k) (inside : b∈a.powersetCard j) : b∈partite q n j :=
  (mem_powersetCard.mp inside).2 ▸ Bulk.Partite.downward legal (mem_powersetCard.mp inside).1

def fragment (X Y : Finset (Physical q n)) (J : CopiesMap q n) (S : Physical q n) :=
  if S∈X then {S} else if S∈Y then J S else ∅

def physicalPiece (r : ℕ) (X Y : Finset (Physical q n)) (J : CopiesMap q n) (Q : Physical q n) :=
  (Q.powersetCard r).biUnion (fragment X Y J)

theorem fragment_disjoint {P z : RecordMap q n} {G : Set (Physical q n)} {ban X Y : Finset (Physical q n)}
    {w} {L : ℕ→ℝ} {ε : ℝ} {J : CopiesMap q n} {F : Grounds q n}
    (st : CopyStage P G ban Y h w L ε z J F) (reserved : X⊆ban) (a b : Physical q n) (ne : a≠b) :
    Disjoint (fragment X Y J a) (fragment X Y J b) := by
  by_cases ax : a∈X <;> by_cases bx : b∈X
  · simpa [fragment,ax,bx] using ne
  · by_cases by' : b∈Y
    · simpa [fragment,ax,bx,by'] using (show a∉J b from fun mem=>(st.records b by').safe a mem |>.2 (reserved ax))
    · simp [fragment,ax,bx,by']
  · by_cases ay : a∈Y
    · simpa [fragment,ax,ay,bx] using (show b∉J a from fun mem=>(st.records a ay).safe b mem |>.2 (reserved bx))
    · simp [fragment,ax,ay,bx]
  · by_cases ay : a∈Y <;> by_cases by' : b∈Y <;> simp [fragment,ax,bx,ay,by']
    exact st.disjoint a ay b by' ne

theorem physical_piece {P z : RecordMap q n} {G : Set (Physical q n)} {ban X Y : Finset (Physical q n)}
    {w} {L : ℕ→ℝ} {ε : ℝ} {J : CopiesMap q n} {F : Grounds q n}
    (st : CopyStage P G ban Y h w L ε z J F) (reserved : X⊆ban)
    (ident : IdentityTo h P G) (good : ∀S∈X,Robust.GoodFace G S) (xRank : X⊆partite q n (h+1))
    (Q : Physical q n) (rank : Q∈partite q n q) (edges : Q.powersetCard (h+1)⊆X∪Y) :
    let piece := physicalPiece (h+1) X Y J Q
    piece.card≤q.choose (h+1)*max 1 w ∧ piece⊆partite q n (h+1) ∧
    Robust.Balanced q (h+1) n (fun e=>if e∈piece then 1 else 0) ∧ ∀e∈piece,Robust.GoodFace G e := by
  intro piece
  let v (S : Physical q n) := if S∈X then delta S else z S
  have data (S) (hs:S∈Q.powersetCard (h+1)) :
      (fragment X Y J S).card ≤ max 1 w ∧ fragment X Y J S⊆partite q n (h+1) ∧
      (∀e∈fragment X Y J S,Robust.GoodFace G e) ∧ (∀e∈(v S).support,Typed (S.image Prod.fst) e) ∧
      (∀I⊆S.image Prod.fst,I.card<h+1 → marginal I (v S)=P (restrict I S)) ∧
      (fun e=>indicator (fragment X Y J S) e-v S e)∈balancedGroup q (h+1) n := by
    by_cases inX : S∈X
    · simp only [fragment,v,ite_eq_left inX,card_singleton,singleton_subset_iff,mem_singleton,forall_eq,delta_support]
      refine ⟨le_max_left ..,xRank inX,good S inX,physical_typed (xRank inX),?_,?_⟩
      · intro I sub small
        rw [delta_marginal]
        have hr := restrict_rank (xRank inX) sub
        exact (ident I.card (by omega) _ hr (good S inX _ (ssubset_of_subset_of_ne (filter_subset ..) (fun eq=>((mem_partite.mp (xRank inX)).1.symm ▸ ((mem_partite.mp hr).1.trans_lt small)).ne (congrArg card eq))))).symm
      · convert (balancedGroup q (h+1) n).zero_mem using 1
        funext e;by_cases eq : e=S <;> simp [indicator,delta,eq]
    · have inY := (mem_union.mp (edges hs)).resolve_left inX
      have row := st.records S inY
      simp only [fragment,v,ite_eq_right inX,ite_eq_left inY]
      refine ⟨row.short.trans (le_max_right ..),row.rank,fun e he=>(row.safe e he).1,row.typed,?_,row.balance⟩
      intro I sub small
      apply row.marginal_eq I sub
      intro eq
      have part : S∈partite q n (h+1) := edge_rank rank hs
      rw [eq,(mem_partite.mp part).2] at small;omega
  have src {e} (he:e∈piece) : ∃S∈Q.powersetCard (h+1),e∈fragment X Y J S := mem_biUnion.mp he
  refine ⟨(card_biUnion_le_card_mul _ _ _ (fun S hs=>(data S hs).1)).trans_eq (by rw [card_powersetCard,(mem_partite.mp rank).1]),
    (fun e he=>by obtain ⟨S,hs,mem⟩ := src he;exact (data S hs).2.1 mem),?_,(fun e he=>by obtain ⟨S,hs,mem⟩ := src he;exact (data S hs).2.2.1 e mem)⟩
  exact candidate_piece Q rank P v (fragment X Y J) (fun S hs=>(data S hs).2.2.2.1) (fun S hs=>(data S hs).2.2.2.2.1)
    (fun S hs=>(data S hs).2.2.2.2.2) (fun S _ T _=>fragment_disjoint st reserved S T)

theorem family_degree (J : Finset (Physical q n)) (rank : J⊆partite q n (h+1)) (C : Physical q n) :
    signedDegree univ (h+1) (indicator J) C=degree J C := by
  simp only [signedDegree,indicator,apply_ite Int.natAbs,Int.natAbs_one,Int.natAbs_zero,←sum_filter,sum_const,smul_eq_mul,mul_one]
  apply congrArg card
  ext e
  simp only [star,mem_filter,mem_powersetCard,subset_univ,true_and]
  exact ⟨fun a=>⟨a.2,a.1.2⟩,fun a=>⟨⟨(mem_partite.mp (rank a.1)).1,a.2⟩,a.1⟩⟩

theorem pool_degree (X Y : Finset (Physical q n)) (J : CopiesMap q n) (C : Physical q n) :
    degree (X∪Y.biUnion J) C≤degree X C+∑S∈Y,degree (J S) C := by
  simp only [degree,filter_union,filter_biUnion]
  exact (card_union_le ..).trans (Nat.add_le_add_left (card_biUnion_le ..) _)

theorem piece_charge {P z : RecordMap q n} {G : Set (Physical q n)} {ban X Y : Finset (Physical q n)}
    {w mult} {L : ℕ→ℝ} {ε : ℝ} {J : CopiesMap q n} {F : Grounds q n}
    (st : CopyStage P G ban Y h w L ε z J F) (reserved : X⊆ban) (blocks : Finset (Physical q n))
    (load : ∀f∈partite q n (h+1),degree blocks f ≤ mult) (legal : blocks⊆partite q n q) (C : Physical q n) :
    (∑Q∈blocks,degree (physicalPiece (h+1) X Y J Q) C)≤(degree X C+∑S∈Y,signedDegree univ (h+1) (indicator (J S)) C)*mult := by
  let pool := X∪Y.biUnion J
  let live (Q) := physicalPiece (h+1) X Y J Q
  have inside (Q) : live Q⊆pool := by
    intro e he
    obtain ⟨S,_,mem⟩ := mem_biUnion.mp he
    unfold fragment at mem
    split at mem
    · exact mem_union_left _ (mem_singleton.mp mem ▸ ‹S∈X›)
    · split at mem
      · exact mem_union_right _ (mem_biUnion.mpr ⟨S,‹_›,mem⟩)
      · exact (notMem_empty _ mem).elim
  have users (f) : (blocks.filter (fun Q=>f∈live Q)).card ≤ mult := by
    apply piece_sharing blocks (powersetCard (h+1)) (fragment X Y J) (fragment_disjoint st reserved) mult _ f
    intro S
    by_cases valid : S∈partite q n (h+1)
    · exact (card_le_card (fun Q h=>mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_powersetCard.mp (mem_filter.mp h).2).1⟩)).trans (load S valid)
    · rw [filter_false_of_mem (fun Q h mem=>valid (edge_rank (legal h) mem)),card_empty]
      exact Nat.zero_le _
  have cnt (Q) : degree (live Q) C=∑ f∈star pool C,if f∈live Q then 1 else 0 := by
    rw [←sum_filter]
    simp only [sum_const,smul_eq_mul,mul_one]
    apply congrArg card
    ext f
    simp only [star,mem_filter]
    exact ⟨fun a=>⟨⟨inside Q a.1,a.2⟩,a.1⟩,fun a=>⟨a.2,a.1.2⟩⟩
  change (∑Q∈blocks,degree (live Q) C)≤_
  simp_rw [cnt];rw [sum_comm]
  calc
    _ ≤ ∑ _∈star pool C,mult := sum_le_sum fun f _=>by simpa only [←sum_filter,sum_const,smul_eq_mul,mul_one] using users f
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      apply Nat.mul_le_mul_right
      exact (pool_degree X Y J C).trans_eq (by congr 1;exact sum_congr rfl (fun S hs=>(family_degree _ (st.records S hs).rank C).symm))

end DesignThresholds.PartiteLift
