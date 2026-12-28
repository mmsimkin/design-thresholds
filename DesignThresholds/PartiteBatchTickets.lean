module

public import DesignThresholds.PartiteGenerations
public import DesignThresholds.PartiteCurrent
public import DesignThresholds.PartiteBatchRepair
public import DesignThresholds.PartiteClosureRepair

@[expose] public section

/-! One physical repair batch with chronologically tagged tickets. The
updated records and the next closed host use the same deletion and retirement sets. -/
noncomputable section
namespace DesignThresholds.PartiteLift.LocalState
open Finset ReservePattern Cascade Flat
open scoped Classical
variable {q n h m k : ℕ} {p : PlacementPlan q h m} {G : Set (Physical q n)} {ε δ : ℝ}
  {orig Y blocks X ban : Finset (Physical q n)}

theorem repaired_tickets (s : LocalState p orig Y blocks X ban G ε) (tags : Flat.Tagged k s.sites s.absorber)
    (drops retired : Finset (Physical q n)) (rq : h+1<q) (large : p.N≤n) (ep : 0<ε) (scale : 1≤ε*n)
    (ds : δ≤p.δ) (es : ε≤p.ε) (host : LowerHost q (h+1) n δ (afterDrops G drops))
    (bounded : ∀T∈afterDrops G drops,T.card=h → (degree (ban∪retired) T:ℝ)≤δ*n) :
    ∃t : LocalState p orig Y blocks (nextX X drops retired) (ban∪retired) (afterDrops G drops) ε,
    ∃new : Flat.Tagged (k+1) t.sites t.absorber,
      (∀i : Flat.Id q n,i.1≤k → (i∈new.ids ↔ i∈tags.ids ∧ i.2.1∈s.survive drops retired)) ∧
      (new.ids \ tags.ids).card≤(s.sites \ s.survive drops retired).card*(2*p.b) := by
  obtain ⟨t,_,_,same⟩ := s.repair drops retired rq large ep scale ds es host bounded
  have before : s.survive drops retired⊆s.sites := filter_subset ..
  have after : s.survive drops retired⊆t.sites := fun _ ht=>s.kept_active drops retired ht
  refine ⟨t,tags.repair before after same,fun _ old=>tags.old_iff before after same old,?_⟩
  have price := tags.repair_charge before after same (fun Q hQ=>by
    obtain ⟨_,off,on⟩ := (t.absState.records Q hQ).size
    exact ⟨on,off⟩)
  exact price.trans (Nat.mul_le_mul_right _ (card_le_card (fun {Q} hQ=>mem_sdiff.mpr ⟨next_subset (orig:=orig) (X:=X) (blocks:=blocks) drops retired (mem_sdiff.mp hQ).1,(mem_sdiff.mp hQ).2⟩)))

end DesignThresholds.PartiteLift.LocalState
