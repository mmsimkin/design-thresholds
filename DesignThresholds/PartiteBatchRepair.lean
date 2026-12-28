module

public import DesignThresholds.PartiteBatch

@[expose] public section

/-! Refill all three levels after one actual partite batch, preserving the
complete signed copies and both physical absorber states at surviving sites. -/
noncomputable section
namespace DesignThresholds.PartiteLift.LocalState
open Finset Replacement Template.Copies Template.Signed
open scoped Classical
variable {q h n m : ℕ} {p : PlacementPlan q h m} {G : Set (Physical q n)} {ε δ : ℝ}
  {orig Y blocks X forbidden : Finset (Physical q n)}

theorem repair (s : LocalState p orig Y blocks X forbidden G ε) (drops retired : Finset (Physical q n))
    (rq : h+1<q) (large : p.N≤n) (ep : 0<ε) (scale : 1≤ε*n) (ds : δ≤p.δ) (es : ε≤p.ε)
    (host : LowerHost q (h+1) n δ (afterDrops G drops))
    (ban : ∀T∈afterDrops G drops,T.card=h → (degree (forbidden∪retired) T:ℝ)≤δ*n) :
    ∃ t : LocalState p orig Y blocks (nextX X drops retired) (forbidden∪retired) (afterDrops G drops) ε,
      (∀j≤h,∀S∈partite q n j,spared h s.P drops S → t.P S=s.P S ∧ t.lowerFresh S=s.lowerFresh S) ∧
      (∀S∈s.keepY drops retired,t.signed S=s.signed S ∧ t.copies S=s.copies S ∧ t.copyFresh S=s.copyFresh S) ∧
      ∀Q∈s.survive drops retired,t.absorber Q=s.absorber Q := by
  let H := afterDrops G drops
  let X' := nextX X drops retired
  let base := forbidden∪retired
  let hold := s.held drops retired
  let keep := s.keepY drops retired
  let ok := s.survive drops retired
  obtain ⟨P,W,low,stable⟩ := p.lower.repair_drops (p.large.1.trans large) (ds.trans p.lowerSmall) G s.P s.lowerFresh s.saved drops host
  have prev : X'⊆X := filter_subset ..
  have within := prev.trans s.inside
  have good (e) (he:e∈X') : Robust.GoodFace H e := fun T sub=>⟨s.actualGood e (prev he) T sub,
    fun C hc cp=>(mem_filter.mp he).2.1 C hc (cp.trans sub.subset)⟩
  have clean (S) (mem:S∈keep) (e) (he:e∈s.copies S) : Robust.GoodFace H e ∧ e∉(base∪X')∪hold := by
    obtain ⟨sy,_,survivors⟩ := mem_filter.mp mem
    obtain ⟨good,notOld⟩ := (s.copyState.records S sy).safe e he
    have old := survivors e he
    refine ⟨fun T sub=>⟨good T sub,fun C hc cs=>old.1 C hc (cs.trans sub.subset)⟩,?_⟩
    intro hx
    rcases mem_union.mp hx with first|held
    · rcases mem_union.mp first with f|x
      · exact (mem_union.mp f).elim (fun bad=>notOld (mem_union_left _ bad)) old.2
      · exact notOld (mem_union_right _ (prev x))
    · obtain ⟨Q,live,found⟩ := mem_biUnion.mp held
      exact (s.kept_extra drops retired live found).2.2.2 S sy he
  have saved := s.copyState.retain (P':=P) (H:=H) (ban':=(base∪X')∪hold) (seed:=keep) (filter_subset ..)
    ((filter_subset ..).trans s.geo.extraRank) (fun S hs T sub sz=>by
      have kept := (mem_filter.mp hs).2.1
      have legal := s.geo.extraRank (mem_filter.mp hs).1
      exact (stable T.card sz T (Bulk.Partite.downward legal sub) (fun R inside=>kept R (inside.trans sub))).1) clean
  have cBan : ∀T∈H,T.card=h → (degree ((base∪X')∪hold) T:ℝ)≤(δ+(1+p.absL h)*ε)*n := by
    intro T live sz
    have xRidge := (Nat.cast_le (α:=ℝ).mpr (degree_mono within T)).trans
      (face_ridge s.geo.originalRank (mul_nonneg ep.le (Nat.cast_nonneg n)) s.geo.ridgeX T sz)
    have pooled := s.held_ridge drops retired rq large ep scale T sz
    have bound (U V : Finset (Physical q n)) : (degree (U∪V) T:ℝ)≤degree U T+(degree V T:ℝ) := by
      exact_mod_cast (show degree (U∪V) T≤degree U T+degree V T by simp only [degree,filter_union];exact card_union_le ..)
    linarith only [bound (base∪X') hold,bound base X',xRidge,pooled,ban T live sz]
  have ext := fun T ht=>show ((star Y T).card:ℝ)≤1*ε*n by simpa only [one_mul] using! s.geo.ridgeY T ht
  obtain ⟨z,J,F,copy,same⟩ := copy_refill P H (p.lower.prior low) ((base∪X')∪hold) Y keep (filter_subset ..) s.geo.extraRank p.copies rq
    (p.large.2.1.trans large) (ds.trans p.copySmall.1) ep (es.trans p.copySmall.2) scale p.positive.le zero_le_one
    (by have := (p.absorbers.placement.positive h).le;linarith) host cBan ext (p.lower.degrees low h le_rfl) _ _ _ saved
  have current := copy.relax (ban':=base∪X') subset_union_left
  obtain ⟨pieces,charges,poolDegree⟩ := p.piece_bounds s.geo rq large ep scale within good low current subset_union_right
  have aBan := union_ridge H base (pool X' Y J) δ p.A ε ban (fun T _ sz=>by
    simpa only [sz,show h+1-h=1 by omega,pow_one] using poolDegree T sz.le)
  have absSaved := s.absState.retain (H:=H) (ban':=base∪pool X' Y J) (seed:=ok) (J':=physicalPiece (h+1) X' Y J) (filter_subset ..)
    (fun Q hs=>s.kept_piece drops retired J (fun S hm=>(same S hm).2.1) hs) (fun Q hs e he=>by
      obtain ⟨clean,avoids,out,_⟩ := s.kept_extra drops retired hs he
      refine ⟨clean,fun hit=>(mem_union.mp hit).elim avoids (fun up=>(mem_union.mp up).elim (fun x=>out (prev x)) ?_)⟩
      intro c
      obtain ⟨S,sy,mem⟩ := mem_biUnion.mp c
      exact ((copy.records S sy).safe e mem).2 (mem_union_right _ (mem_biUnion.mpr ⟨Q,hs,he⟩)))
  obtain ⟨d,abs,fixed⟩ := absorber_refill H (base∪pool X' Y J) (eligible h blocks orig X') ok (fun _ hx=>s.kept_active drops retired hx)
    _ p.absorbers rq (p.large.2.2.trans large) (ds.trans p.absSmall.1) ep (es.trans p.absSmall.2) scale p.a0 host aBan pieces charges _ absSaved
  exact ⟨⟨s.geo,within,good,P,W,low,z,J,F,current,d,abs⟩,stable,same,fixed⟩

end DesignThresholds.PartiteLift.LocalState
