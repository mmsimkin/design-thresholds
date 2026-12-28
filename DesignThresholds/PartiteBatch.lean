module

public import DesignThresholds.PartiteInitialState

@[expose] public section

/-! Exact dependency tests after a batch of deletions and retirements.
Surviving block sites remain admissible and all rows of their piece are pinned. -/
noncomputable section
namespace DesignThresholds.PartiteLift
open Finset Template.Copies Template.Signed Replacement
open scoped Classical
variable {q n h m : ℕ} {p : PlacementPlan q h m} {G : Set (Physical q n)} {ε : ℝ}
  {orig Y blocks X ban : Finset (Physical q n)}

def safeFace (drops retired : Finset (Physical q n)) (e : Physical q n) : Prop :=
  (∀C∈drops,¬C⊆e) ∧ e∉retired

def nextX (X drops retired : Finset (Physical q n)) := X.filter (safeFace drops retired)

namespace LocalState
variable (s : LocalState p orig Y blocks X ban G ε)

def keepY (drops retired : Finset (Physical q n)) :=
  Y.filter fun S=>spared h s.P drops S ∧ ∀e∈s.copies S,safeFace drops retired e

def survive (drops retired : Finset (Physical q n)) :=
  (eligible h blocks orig X).filter fun Q=>spared h s.P drops Q ∧
    ∀e∈physicalPiece (h+1) X Y s.copies Q ∪ (s.absorber Q).extra,safeFace drops retired e

def held (drops retired : Finset (Physical q n)) := (s.survive drops retired).biUnion (fun i=>(s.absorber i).extra)

include s in
theorem fragment_active (Q) (use : Q∈eligible h blocks orig X) {S} (hs:S∈Q.powersetCard (h+1)) :
    S∈X ∨ S∈Y := by
  have legal := s.geo.boundaries Q (mem_filter.mp use).1 hs
  exact (mem_union.mp legal).elim (fun old=>Or.inl ((mem_filter.mp use).2 (mem_inter.mpr ⟨hs,old⟩))) Or.inr

theorem next_subset (drops retired : Finset (Physical q n)) :
    eligible h blocks orig (nextX X drops retired)⊆eligible h blocks orig X := fun _ mem=>
  mem_filter.mpr ⟨(mem_filter.mp mem).1,(mem_filter.mp mem).2.trans (filter_subset ..)⟩

theorem kept_active (drops retired : Finset (Physical q n)) {Q} (survive:Q∈s.survive drops retired) :
    Q∈eligible h blocks orig (nextX X drops retired) := by
  obtain ⟨use,_,safe⟩ := mem_filter.mp survive
  refine mem_filter.mpr ⟨(mem_filter.mp use).1,fun S hs=>?_⟩
  obtain ⟨b,original⟩ := mem_inter.mp hs
  have inX := (mem_filter.mp use).2 (mem_inter.mpr ⟨b,original⟩)
  apply mem_filter.mpr ⟨inX,safe S (mem_union_left _ (mem_biUnion.mpr ⟨S,b,?_⟩))⟩
  simp [fragment,inX]

theorem kept_piece (drops retired : Finset (Physical q n)) (J : CopiesMap q n)
    (same : ∀S∈s.keepY drops retired,J S=s.copies S) {Q} (kept:Q∈s.survive drops retired) :
    physicalPiece (h+1) (nextX X drops retired) Y J Q=physicalPiece (h+1) X Y s.copies Q := by
  obtain ⟨use,sparedQ,safe⟩ := mem_filter.mp kept
  apply biUnion_congr rfl
  intro S hs
  rcases s.fragment_active Q use hs with inX|inY
  · have nx := (mem_filter.mp (s.kept_active drops retired kept)).2 (mem_inter.mpr ⟨hs,s.inside inX⟩)
    simp [fragment,inX,nx]
  · have noX : S∉X := fun hx=>disjoint_left.mp s.geo.disjoint (s.inside hx) inY
    have ks : S∈s.keepY drops retired := mem_filter.mpr ⟨inY,fun T sub=>sparedQ T (sub.trans (mem_powersetCard.mp hs).1),fun e he=>safe e
      (mem_union_left _ (mem_biUnion.mpr ⟨S,hs,by simpa only [fragment,ite_eq_right noX,ite_eq_left inY] using he⟩))⟩
    have nx : S∉nextX X drops retired := fun mem=>noX (mem_filter.mp mem).1
    simp [fragment,nx,noX,inY,same S ks]

theorem kept_extra (drops retired : Finset (Physical q n)) {Q} (use:Q∈s.survive drops retired) {e} (he:e∈(s.absorber Q).extra) :
    Robust.GoodFace (afterDrops G drops) e ∧ e∉ban∪retired ∧ e∉X ∧ ∀S∈Y,e∉s.copies S := by
  have row := s.absState.records Q (mem_filter.mp use).1
  obtain ⟨good,forbidden⟩ := row.safe e he
  have safe := (mem_filter.mp use).2.2 e (mem_union_right _ he)
  refine ⟨fun T sub=>⟨good T sub,fun C hc inside=>safe.1 C hc (inside.trans sub.subset)⟩,
    fun mem=>(mem_union.mp mem).elim (fun b=>forbidden (mem_union_left _ b)) safe.2,fun hx=>forbidden (mem_union_right _ (mem_union_left _ hx)),
    fun S hs piece=>forbidden (mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨S,hs,piece⟩)))⟩

theorem extra_degree (rq : h+1<q) (large : p.N≤n) (ep : 0<ε) (scale : 1≤ε*n) (C : Physical q n) (small : C.card≤h) :
    (∑Q∈eligible h blocks orig X,(degree (s.absorber Q).extra C:ℝ))≤p.absL C.card*ε*(n:ℝ)^(h+1-C.card) := by
  obtain ⟨_,charges,_⟩ := p.piece_bounds s.geo rq large ep scale s.inside s.actualGood s.saved s.copyState subset_union_right
  have cap := s.absState.load p.absorbers (p.large.2.2.trans large) scale ep.le charges C small
  simp only [copyOccurrences,degree_levelOccurrences _ _ _ _ _ (empty_subset _),degree,filter_empty,card_empty,zero_add,Nat.cast_sum] at cap
  exact (sum_congr rfl (fun S hs=>congrArg (fun x : ℕ=>(x:ℝ)) (family_degree _ (s.absState.records S hs).rank C).symm)).le.trans cap

theorem held_ridge (drops retired : Finset (Physical q n)) (rq : h+1<q) (large : p.N≤n) (ep : 0<ε) (scale : 1≤ε*n)
    (T : Physical q n) (sz:T.card=h) : (degree (s.held drops retired) T:ℝ)≤p.absL h*ε*n := by
  have all := s.extra_degree rq large ep scale T sz.le
  rw [sz,show h+1-h=1 by omega,pow_one] at all
  have full : (degree (s.held drops retired) T:ℝ)≤∑Q∈s.survive drops retired,(degree (s.absorber Q).extra T:ℝ) := by
    exact_mod_cast (show degree (s.held drops retired) T≤∑Q∈s.survive drops retired,degree (s.absorber Q).extra T by
      simp only [held,degree,filter_biUnion];exact card_biUnion_le ..)
  exact full.trans ((sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _=>Nat.cast_nonneg _)).trans all)

end LocalState
end DesignThresholds.PartiteLift
