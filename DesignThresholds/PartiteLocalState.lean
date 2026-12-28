module

public import DesignThresholds.PartitePlacementPlan

@[expose] public section

/-! Current local records of the repaired partite physical template and
uniform estimates for their underlying physical face pools. -/
noncomputable section
namespace DesignThresholds.PartiteLift
open Finset Replacement Template.Copies Template.Signed
open scoped Classical
variable {q h n mult : ℕ} {ε δ : ℝ}

def eligible (h : ℕ) (blocks original X : Finset (Physical q n)) := Template.eligible blocks (powersetCard (h+1)) original X
def pool (X Y : Finset (Physical q n)) (J : CopiesMap q n) := X∪Y.biUnion J

structure LocalState (p : PlacementPlan q h mult) (original Y blocks X forbidden : Finset (Physical q n))
    (G : Set (Physical q n)) (ε : ℝ) where
  geo : StaticGeometry q h n mult original Y blocks ε
  inside : X⊆original
  actualGood : ∀S∈X,Robust.GoodFace G S
  P : RecordMap q n
  lowerFresh : Grounds q n
  saved : p.lower.saved G P lowerFresh
  signed : RecordMap q n
  copies : CopiesMap q n
  copyFresh : Grounds q n
  copyState : CopyStage P G (forbidden∪X) Y h (topWidth q h p.M) p.copyL ε signed copies copyFresh
  absorber : Physical q n→AbsData q n
  absState : AbsStage h p.b G (forbidden∪pool X Y copies) (eligible h blocks original X)
    (physicalPiece (h+1) X Y copies) p.absL ε absorber

theorem union_ridge (G : Set (Physical q n)) (forbidden X : Finset (Physical q n)) (δ K ε : ℝ)
    (base : ∀T∈G,T.card=h → (degree forbidden T:ℝ)≤δ*n)
    (extra : ∀T∈G,T.card=h → (degree X T:ℝ)≤K*ε*n) :
    ∀T∈G,T.card=h → (degree (forbidden∪X) T:ℝ)≤(δ+K*ε)*n := by
  intro T good sz
  have cap := Nat.cast_le (α:=ℝ).mpr (show degree (forbidden∪X) T≤degree forbidden T+degree X T by
    simp only [degree,filter_union];exact card_union_le ..)
  rw [Nat.cast_add] at cap
  rw [add_mul];exact cap.trans (add_le_add (base T good sz) (extra T good sz))

namespace PlacementPlan
variable (p : PlacementPlan q h mult) {G : Set (Physical q n)} {P z : RecordMap q n} {F W : Grounds q n}
  {X Y orig blocks ban : Finset (Physical q n)} {J : CopiesMap q n}

theorem copy_degree (geo : StaticGeometry q h n mult orig Y blocks ε) (hn : p.N≤n) (ep : 0<ε) (scale : 1≤ε*n)
    (low : p.lower.saved G P W) (st : CopyStage P G ban Y h (topWidth q h p.M) p.copyL ε z J F) (C : Physical q n) (small : C.card≤h) :
    (∑S∈Y,(signedDegree univ (h+1) (indicator (J S)) C:ℝ))≤p.copyL C.card*ε*(n:ℝ)^(h+1-C.card) := by
  have cap := st.load p.copies (p.large.2.1.trans hn) scale p.positive.le zero_le_one ep.le
    (fun T ht=>by simpa only [one_mul] using! geo.ridgeY T ht) (p.lower.degrees low h le_rfl) C small
  simpa only [copyOccurrences,degree_levelOccurrences _ _ _ _ _ (empty_subset _),degree,filter_empty,card_empty,zero_add,Nat.cast_sum] using cap

theorem piece_bounds (geo : StaticGeometry q h n mult orig Y blocks ε) (rq : h+1<q) (hn : p.N≤n) (ep : 0<ε) (scale : 1≤ε*n) (inside : X⊆orig)
    (good : ∀S∈X,Robust.GoodFace G S) (low : p.lower.saved G P W)
    (st : CopyStage P G ban Y h (topWidth q h p.M) p.copyL ε z J F) (reserved : X⊆ban) :
    let used := eligible h blocks orig X
    let root := physicalPiece (h+1) X Y J
    (∀ Q∈used,(root Q).card≤q.choose (h+1)*max 1 (topWidth q h p.M) ∧ root Q⊆partite q n (h+1) ∧
       Robust.Balanced q (h+1) n (fun e=>if e∈root Q then 1 else 0) ∧ (∀e∈root Q,Robust.GoodFace G e)) ∧
    (∀ C : Physical q n,C.card≤h → (∑ Q∈used,(degree (root Q) C:ℝ))≤(p.A*mult)*ε*(n:ℝ)^(h+1-C.card)) ∧
    ∀ C : Physical q n,C.card≤h → (degree (pool X Y J) C:ℝ)≤p.A*ε*(n:ℝ)^(h+1-C.card) := by
  intro used root
  have sub : used⊆blocks := filter_subset ..
  have combined (C : Physical q n) (small : C.card≤h) :
      (degree X C:ℝ)+∑S∈Y,(signedDegree univ (h+1) (indicator (J S)) C:ℝ)≤p.A*ε*(n:ℝ)^(h+1-C.card) := by
    have act := (Nat.cast_le (α:=ℝ).mpr (degree_mono inside C)).trans (ridge_down geo.originalRank (Nat.le_succ _) ep.le geo.ridgeX (by omega) C small)
    have copy := p.copy_degree geo hn ep scale low st C small
    have ceiling := mul_le_mul_of_nonneg_right (p.bounds C.card small) (mul_nonneg ep.le (pow_nonneg (Nat.cast_nonneg n) (h+1-C.card)))
    linarith only [act,copy,ceiling]
  refine ⟨?_,?_,?_⟩
  · intro Q member
    have eligible := (mem_filter.mp member).2
    refine physical_piece st reserved (p.lower.units low) good (inside.trans geo.originalRank) Q (geo.blocksRank (sub member)) ?_
    intro S hs
    exact (mem_union.mp (geo.boundaries Q (sub member) hs)).elim (fun old=>mem_union_left _ (eligible (mem_inter.mpr ⟨hs,old⟩))) (mem_union_right _)
  · intro C small
    have charge := Nat.cast_le (α:=ℝ).mpr (piece_charge st reserved used (fun f hf=>(degree_mono sub f).trans (geo.sharing f hf)) (sub.trans geo.blocksRank) C)
    push_cast at charge
    exact charge.trans ((mul_le_mul_of_nonneg_right (combined C small) (Nat.cast_nonneg _)).trans_eq (by ring))
  · intro C small
    have estimate := Nat.cast_le (α:=ℝ).mpr (pool_degree X Y J C)
    simp only [Nat.cast_add,Nat.cast_sum] at estimate
    apply estimate.trans
    rw [sum_congr rfl (fun S hs=>congrArg (fun x : ℕ=>(x:ℝ)) (family_degree _ (st.records S hs).rank C).symm)]
    exact combined C small

end PlacementPlan
end DesignThresholds.PartiteLift
