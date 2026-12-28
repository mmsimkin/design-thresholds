module

public import DesignThresholds.StaticBatches

@[expose] public section

/-! Attach independent off and on states to every potential balanced piece.
Their additional faces are disjoint across all pieces and avoid the entire
pool of physical copies. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset Replacement PartiteLift PartiteAbsorber RefinedAbsorption
open scoped Classical
variable {q n h : ℕ} {S : Type}

theorem static_abs_batch (sites : Finset S) (piece : S→Finset (Physical q n)) (host : Finset (Physical q n))
    (ranks : ∀ s∈sites,piece s⊆partite q n (h+1)) (balanced : ∀s∈sites,Robust.Balanced q (h+1) n (fun e => if e∈piece s then 1 else 0))
    {w vars b : ℕ} (old : ∀s∈sites,((piece s).biUnion id).card≤w) (room : w<n)
    (pattern : ∀ (O : Physical q n) (J : Finset (Physical q n)), O.card≤w → O.card<n →
      J⊆O.powersetCard (h+1) → J⊆partite q n (h+1) → Robust.Balanced q (h+1) n (fun e => if e∈J then 1 else 0) →
      ∃ N≤vars,Nonempty (ColoredRooted O J (h+1) N b))
    {n₀ : ℕ} {B : ℕ→ℝ} {M a ε δ₀ ε₀ : ℝ}
    (cal : PlacementCalibration (h+1) (b*2^(h+1)) (w+vars) b M a B δ₀ ε₀ n₀)
    (rq : h+1<q) (hn : n₀≤n) (ep : 0<ε) (small : ε≤ε₀) (ap : 0≤a) (scale : 1≤ε*n)
    (ban : ∀ C∈partite q n h,(degree host C:ℝ)≤a*ε*n)
    (source : ∀ C : Physical q n,C.card≤h →
      ((sites.filter (fun s => ∃e∈piece s,C⊆e)).card:ℝ)*b≤M*ε*(n:ℝ)^(h+1-C.card)) :
    ∃ d : S→AbsData q n,(∀s∈sites,AbsValid h b (fullHost q n) host (piece s) (d s)) ∧
      (sites : Set S).PairwiseDisjoint (fun s => (d s).extra) ∧ ∀ C : Physical q n,C.card≤h →
        (degree (sites.biUnion (fun s => (d s).extra)) C:ℝ)≤B C.card*ε*(n:ℝ)^(h+1-C.card) := by
  let ok (s : S) (E : Finset (Physical q n)) := ∃d : AbsData q n,AbsValid h b (fullHost q n) host (piece s) d ∧ d.extra=E
  obtain ⟨J,work,apart,_,load⟩ := sparse_placements sites b {C | C.card≤h} (fun C => B C.card*ε*(n:ℝ)^(h+1-C.card))
    (fun s C => ∃e∈piece s,C⊆e) ok (·∈partite q n (h+1))
    (fun C sc => source_room cal hn ep.le scale C.card (Nat.lt_succ_of_le sc) _ (by
      convert source C sc using 1
      congr 3;ext s;simp)) (by
      intro s hs W legal budget
      let O := (piece s).biUnion id
      have pool : piece s⊆O.powersetCard (h+1) := fun e he => mem_powersetCard.mpr ⟨subset_biUnion_of_mem id he,(mem_partite.mp (ranks s hs he)).1⟩
      obtain ⟨N,ns,⟨c⟩⟩ := pattern O (piece s) (old s hs) ((old s hs).trans_lt room) pool (ranks s hs) (balanced s hs)
      obtain ⟨d,valid,sep,off,peak⟩ := make_absorber (piece s) O c pool (fullHost q n) id W host cal rq hn ep small cal.good_pos.le ap
        (Nat.add_le_add (old s hs) ns) (full_lowerHost ..)
        (fun e he C inside => by exact Bulk.Partite.downward (ranks s hs he) inside.subset)
        (fun C hc sz => by simpa using ban C (sz ▸ hc)) (fun e he => (mem_partite.mp (legal e he)).1) budget
      refine ⟨d.extra,⟨d,valid,rfl⟩,valid.rank,valid.size.1,disjoint_left.mpr (fun e he => by simpa using off e he),?_⟩
      intro e he C sc ce miss
      apply peak e he C ce sc
      intro inOld
      obtain ⟨u,hu,sub⟩ := valid.parent e he
      exact miss ⟨u,hu,fun x hx => sub (mem_sdiff.mpr ⟨ce hx,fun hf => disjoint_left.mp sep (inOld hx) hf⟩)⟩)
  let empty : AbsData q n := ⟨∅,∅,∅,∅⟩
  let d (s : S) := if hs : s∈sites then (work s hs).choose else empty
  have spec (s : S) (hs : s∈sites) : AbsValid h b (fullHost q n) host (piece s) (d s) ∧ (d s).extra=J s := by
    simpa only [d,dite_eq_left hs] using (work s hs).choose_spec
  refine ⟨d,fun s hs => (spec s hs).1,?_,?_⟩
  · intro i hi j hj ne
    change Disjoint (d i).extra (d j).extra
    rw [(spec i hi).2,(spec j hj).2];exact apart hi hj ne
  · rwa [biUnion_congr rfl (fun s hs => (spec s hs).2)]

end DesignThresholds.PartiteList
