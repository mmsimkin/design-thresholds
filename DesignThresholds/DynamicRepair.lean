module

public import DesignThresholds.DynamicPlan

@[expose] public section

/-! One complete repair of the ordinary physical template after a batch. -/
noncomputable section
namespace DesignThresholds.Template.TopPlacement.DynamicState
open Signed Replacement Finset
open scoped Classical

variable {n q h b : ℕ} {p : DynamicPlan q h b} {original Y blocks X forbidden : Finset (Site n)} {good : Site n→Prop} {ε : ℝ}
variable (s : DynamicState p original Y blocks X forbidden good ε)

/-- Keep exactly the Y-records whose lower dependencies and copy faces
avoid this batch. Every surviving absorber has all its Y children here. -/
def copySurvivors (drops retired : Finset (Site n)) :=
  Y.filter (fun S => lowerSpared h s.P drops S ∧ ∀ f∈s.copies.copy S, ∀ C∈drops∪retired, ¬C⊆f)

private theorem children_survive (drops retired : Finset (Site n)) {t : Site n}
    (survives : t∈s.survivors drops retired) {S : Site n} (hs:S∈t.powersetCard (h+1)) :
    (S∈X ∧ S∈survivedX X drops retired) ∨ S∈s.copySurvivors drops retired := by
  let used := eligible blocks (powersetCard (h+1)) original X
  obtain ⟨ht,no⟩ := mem_sdiff.mp survives
  obtain ⟨safe,top⟩ := (survives_batch (p.hierarchy.physical s.saved) used drops retired s.allFaces ht).mp no
  obtain ⟨tb,eligible⟩ := mem_filter.mp ht
  rcases mem_union.mp (s.abstract.supported t tb hs) with sx|sy
  · have x := eligible (mem_inter.mpr ⟨hs,sx⟩)
    have face : S∈s.allFaces t := mem_union_left _ (mem_biUnion.mpr
      ⟨S,hs,by rw [show s.copies.copy S={S} from s.copies.system.identity S x]; exact mem_singleton_self _⟩)
    exact Or.inl ⟨x,mem_filter.mpr ⟨x,fun C hc => top S face C (mem_union_left _ hc),fun ret =>
      top S face S (mem_union_right _ ret) (Subset.rfl)⟩⟩
  · exact Or.inr (mem_filter.mpr ⟨sy,fun T sub => safe T (sub.trans (mem_powersetCard.mp hs).1),
      fun f hf => top f (mem_union_left _ (mem_biUnion.mpr ⟨S,hs,hf⟩))⟩)

theorem tickets_outside {drops retired : Finset (Site n)}
    (after : DynamicState p original Y blocks (survivedX X drops retired) (forbidden∪retired) (goodAfter good drops) ε)
    (stable : ∀ t∈s.survivors drops retired, after.absorbers.off t=s.absorbers.off t ∧ after.absorbers.on t=s.absorbers.on t) :
    ∀ t∉batchHits s.P h (eligible blocks (powersetCard (h+1)) original X) s.allFaces drops retired,
      ∀ bit Q, (t,bit,Q)∈after.tickets ↔ (t,bit,Q)∈s.tickets := by
  intro t clear bit Q
  let used := eligible blocks (powersetCard (h+1)) original X
  let newUsed := eligible blocks (powersetCard (h+1)) original (survivedX X drops retired)
  have subset : newUsed⊆used := fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,((mem_filter.mp hi).2).trans (filter_subset ..)⟩
  rw [after.ticket_mem,s.ticket_mem]
  by_cases active : t∈used
  · have ok := mem_sdiff.mpr ⟨active,clear⟩
    have next := eligible_after_batch s.P original X blocks s.copies.copy s.absorbers.extra drops retired s.copies.system.identity ok
    obtain ⟨off,on⟩ := stable t ok
    rw [off,on]
    exact ⟨fun m => ⟨active,m.2⟩,fun m => ⟨next,m.2⟩⟩
  · exact ⟨fun a => (active (subset a.1)).elim,fun a => (active a.1).elim⟩

theorem repair (large : p.order≤n) (pos : 0<ε) (small : ε≤p.tolerance) (scale : 1≤ε*n)
    (drops retired : Finset (Site n)) (nonempty : ∀ D∈drops, D.Nonempty)
    (δ : ℝ) (hδ : δ≤p.tolerance)
    (missing : ∀ C : Site n, C.card<h → goodAfter good drops C →
      ((univ.filter (fun x => x∉C ∧ ¬goodAfter good drops (insert x C))).card:ℝ)≤δ*n)
    (avoid : ∀ C : Site n, C.card=h → goodAfter good drops C → (degree (forbidden∪retired) C:ℝ)≤δ*n) :
    ∃ after : DynamicState p original Y blocks (survivedX X drops retired) (forbidden∪retired) (goodAfter good drops) ε,
      (∀ t∈s.survivors drops retired, after.absorbers.off t=s.absorbers.off t ∧ after.absorbers.on t=s.absorbers.on t ∧
        after.absorbers.extra t=s.absorbers.extra t) ∧
      (∀ S∈s.copySurvivors drops retired, after.copies.copy S=s.copies.copy S) ∧
      ∀ t∉batchHits s.P h (eligible blocks (powersetCard (h+1)) original X) s.allFaces drops retired,
        ∀ bit Q, (t,bit,Q)∈after.tickets ↔ (t,bit,Q)∈s.tickets := by
  classical
  let used := eligible blocks (powersetCard (h+1)) original X
  let nextX := survivedX X drops retired
  let nextUsed := eligible blocks (powersetCard (h+1)) original nextX
  let kept := s.survivors drops retired
  let nextGood := goodAfter good drops
  let blocked := forbidden∪retired
  let E := kept.biUnion s.absorbers.extra
  let keepY := s.copySurvivors drops retired
  have xold : nextX⊆X := filter_subset ..
  have xor : nextX⊆original := xold.trans s.subset
  have ysub : keepY⊆Y := filter_subset ..
  have kold : kept⊆used := sdiff_subset
  have knew : kept⊆nextUsed := eligible_after_batch s.P original X blocks s.copies.copy s.absorbers.extra drops retired s.copies.system.identity
  have nL : p.lowerN≤n := (le_max_left ..).trans large
  have nC : p.copyStart≤n := ((le_max_left ..).trans (le_max_right ..)).trans large
  have nA : p.extraStart≤n := ((le_max_right ..).trans (le_max_right ..)).trans large
  obtain ⟨P',W',lower,stableLower⟩ := p.hierarchy.repair_drops nL good s.P s.W s.saved s.empty s.downward drops nonempty
    (hδ.trans p.δle.1) missing
  have physical := p.hierarchy.physical lower
  have poolOff : Disjoint ((X∪Y).biUnion s.copies.copy) E := disjoint_left.mpr fun f pool em => by
    obtain ⟨t,ht,xf⟩ := mem_biUnion.mp em
    exact disjoint_left.mp (s.absorbers.installed.avoids t (kold ht)) xf pool
  have oldFace {f : Site n} (fx:f∈X) : f∈(X∪Y).biUnion s.copies.copy :=
    mem_biUnion.mpr ⟨f,mem_union_left _ fx,by rw [show s.copies.copy f={f} from s.copies.system.identity f fx]; exact mem_singleton_self _⟩
  have oldLeg {f : Site n} (fx:f∈X) : f∉forbidden ∧ ∀ C⊆f, C.card≤h → good C :=
    (s.copies.system.allowed f (mem_union_left _ fx) f (by rw [s.copies.system.identity f fx]; exact mem_singleton_self _)).2
  have fullOff : Disjoint nextX (blocked∪E) := by
    apply disjoint_left.mpr
    intro f fx mem
    obtain ⟨old,_,ret⟩ := mem_filter.mp fx
    rcases mem_union.mp mem with ban|extra
    · exact (mem_union.mp ban).elim (oldLeg old).1 ret
    · exact disjoint_left.mp poolOff (oldFace old) extra
  have extraRidge (C : Site n) (sz:C.card=h) : (degree E C:ℝ)≤p.cap h*ε*n := by
    have inc : E⊆(X∪Y).biUnion s.copies.copy∪used.biUnion s.absorbers.extra :=
      fun f hf => by obtain ⟨t,ht,mem⟩ := mem_biUnion.mp hf; exact mem_union_right _ (mem_biUnion.mpr ⟨t,kold ht,mem⟩)
    have degreeCap := s.absorbers.installed.degrees C sz.le
    rw [sz,show h+1-h=1 by omega,pow_one] at degreeCap
    exact (Nat.cast_le.mpr (degree_mono inc C)).trans degreeCap
  have cap := forbidden_union_bound blocked E nextGood δ (p.cap h) ε avoid extraRidge
  have rkX := xor.trans s.abstract.reserve_rank
  have xy : Disjoint nextX Y := s.abstract.disjoint.mono_left xor
  have priorXY := s.abstract.disjoint.mono_left s.subset
  have keptGeom (S) (hs:S∈keepY) (f) (mem:f∈s.copies.copy S) : f∉nextX ∧ f∉blocked∪E ∧ ∀ C⊆f, C.card≤h → nextGood C := by
    obtain ⟨sy,_,check⟩ := mem_filter.mp hs
    have oldPool : f∈(X∪Y).biUnion s.copies.copy := mem_biUnion.mpr ⟨S,mem_union_right _ sy,mem⟩
    have row := s.copies.system.allowed S (mem_union_right X sy) f mem
    have only : f∉nextX := by
      intro xf
      have orig := xold xf
      have diff : S≠f := fun eq => disjoint_left.mp priorXY orig (eq ▸ sy)
      have d := s.copies.system.distinct S (mem_union_right X sy) f (mem_union_left _ orig) diff
      exact disjoint_left.mp d mem (by rw [s.copies.system.identity f orig]; exact mem_singleton_self _)
    refine ⟨only,fun inAll => (mem_union.mp inAll).elim (fun ban => (mem_union.mp ban).elim row.2.1
      (fun ret => check f mem f (mem_union_right _ ret) (Subset.rfl))) (disjoint_left.mp poolOff oldPool),?_⟩
    intro C sub sz
    exact ⟨row.2.2 C sub sz,fun D hd ds => check f mem D (mem_union_left _ hd) (ds.trans sub)⟩
  obtain ⟨strong,sameCopies⟩ := repair_copy_state (forbidden:=blocked∪E) s.copies p.one rkX s.abstract.uniform xy priorXY fullOff
    keepY ysub ysub (fun S hs T sub => by
      have spared := (mem_filter.mp hs).2.1
      have size := mem_ordinary.mp (s.abstract.uniform (ysub hs))
      have lt := card_lt_card sub
      exact (stableLower T (by omega) (fun A inc => spared A (inc.trans sub.subset))).1.symm)
    keptGeom (fun S hs => p.recipes n nC nextGood P' W' physical S (mem_ordinary.mp (s.abstract.uniform (mem_sdiff.mp hs).1)))
    W' physical (fun S hs C sub sz => by
      obtain ⟨old,no,_⟩ := mem_filter.mp hs
      exact ⟨(oldLeg old).2 C sub sz,fun D hd ds => no D hd (ds.trans sub)⟩)
    p.lowerPos.le (Nat.cast_nonneg _) zero_le_one (p.capPos h).le p.copyCal nC pos
    (hδ.trans p.δle.2.1) (small.trans p.εle.1) scale missing cap
    (fun C sz => by simpa only [one_mul] using (Nat.cast_le.mpr (degree_mono xor C)).trans (s.ridgeX C sz)) s.ridgeY
  let copies := strong.drop_extra
  have unchangedY (S) (hs:S∈keepY) : copies.copy S=s.copies.copy S := (sameCopies S hs).2.2.2.2.1
  have children (t) (ht:t∈kept) (S) (hs:S∈t.powersetCard (h+1)) :
      S∈X∪Y ∧ S∈nextX∪Y ∧ s.copies.copy S=copies.copy S := by
    rcases s.children_survive drops retired ht hs with ⟨sx,nx⟩|sy
    · exact ⟨mem_union_left _ sx,mem_union_left _ nx,(s.copies.system.identity S sx).trans (copies.system.identity S nx).symm⟩
    · exact ⟨mem_union_right _ (ysub sy),mem_union_right _ (ysub sy),(unchangedY S sy).symm⟩
  have surviveExtras (t) (ht:t∈kept) (f) (mem:f∈s.absorbers.extra t) :
      f∉(nextX∪Y).biUnion copies.copy ∧ f∉blocked ∧ ∀ C⊆f, C.card≤h → nextGood C := by
    have safe := ((survives_batch (p.hierarchy.physical s.saved) used drops retired s.allFaces (kold ht)).mp (mem_sdiff.mp ht).2).2
      f (mem_union_right _ mem)
    have leg := s.absorbers.installed.legal t (kold ht) f mem
    refine ⟨?_,fun ban => (mem_union.mp ban).elim leg.2.1 (fun ret => safe f (mem_union_right _ ret) (Subset.rfl)),
      fun C sub sz => ⟨leg.2.2 C sub sz,fun D hd ds => safe D (mem_union_left _ hd) (ds.trans sub)⟩⟩
    intro inf
    obtain ⟨S,hs,m⟩ := mem_biUnion.mp inf
    exact (strong.system.allowed S hs f m).2.1 (mem_union_right _ (mem_biUnion.mpr ⟨t,ht,mem⟩))
  have rankB (t) (ht:t∈nextUsed) := mem_ordinary.mp (s.abstract.blocks_sub (mem_filter.mp ht).1)
  have supported (t) (ht:t∈nextUsed) : t.powersetCard (h+1)⊆nextX∪Y := by
    intro f hf
    obtain ⟨tb,eligible⟩ := mem_filter.mp ht
    rcases mem_union.mp (s.abstract.supported t tb hf) with fx|fy
    · exact mem_union_left _ (eligible (mem_inter.mpr ⟨hf,fx⟩))
    · exact mem_union_right _ fy
  have load (S) (hs:S∈nextX∪Y) : (nextUsed.filter (S∈powersetCard (h+1) ·)).card≤b :=
    (card_le_card (filter_subset_filter _ (filter_subset ..))).trans (s.abstract.face_load S ((union_subset (xor.trans subset_union_left) subset_union_right) hs))
  obtain ⟨absorbers,stable⟩ := repair_absorber_state s.absorbers copies.system nextUsed kept kold knew children surviveExtras
    (fun t ht => p.patterns copies.system t (rankB t (mem_sdiff.mp ht).1) (supported t (mem_sdiff.mp ht).1))
    (union_subset rkX s.abstract.uniform) rankB supported load (p.copyPos h).le (le_refl _) p.extraCal nA pos
    (hδ.trans p.δle.2.2) (small.trans p.εle.2) scale missing (fun C sz gd => by simpa only [zero_mul,add_zero] using avoid C sz gd)
  have emp : nextGood ∅ := ⟨s.empty,fun D hd sub => (nonempty D hd).ne_empty (Finset.subset_empty.mp sub)⟩
  let after : DynamicState p original Y blocks nextX blocked nextGood ε :=
    ⟨s.abstract,xor,s.ridgeX,s.ridgeY,s.ridgeBlocks,emp,
      fun S hs C sub => ⟨s.downward S hs.1 C sub,fun D hd ds => hs.2 D hd (ds.trans sub)⟩,P',W',lower,copies,absorbers⟩
  have keptStates (t) (ht:t∈kept) : after.absorbers.off t=s.absorbers.off t ∧ after.absorbers.on t=s.absorbers.on t ∧
      after.absorbers.extra t=s.absorbers.extra t := by
    obtain ⟨_,_,_,extras,off,on⟩ := stable t ht
    exact ⟨off,on,extras⟩
  exact ⟨after,keptStates,unchangedY,s.tickets_outside after (fun t ht => ⟨(keptStates t ht).1,(keptStates t ht).2.1⟩)⟩

end DesignThresholds.Template.TopPlacement.DynamicState
