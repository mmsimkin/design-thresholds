module

public import DesignThresholds.RankOneRelocate

@[expose] public section

/-! A persistent rank-one template. A retirement deletes optional vertices
and relocates affected auxiliary vertices in their original parts. The
number of newly issued physical blocks is charged to new retirements. -/
noncomputable section
namespace DesignThresholds.RankOne
open Finset Bulk.Partite
open scoped Classical
variable {q n B : ℕ}

structure State (q n B : ℕ) (original fixed retired : Finset (Face q n)) where
  aux : Finset (Face q n)
  blocks : Finset (Face q n)
  snapshot : Snapshot q n B (original \ retired) aux blocks
  avoid : Disjoint aux (fixed∪retired)

namespace State
variable {original fixed retired : Finset (Face q n)}

theorem initial (q : ℕ) (hq : 0<q) : ∃ B : ℕ,∀ η : ℝ,0<η → ∃ ε : ℝ,0<ε ∧
    ∀ᶠ n : ℕ in Filter.atTop,∀ X fixed : Finset (Face q n),X⊆partite q n 1 → (X.card:ℝ)≤ε*n →
      η*n+X.card+fixed.card<n → ∃ z : State q n B X fixed ∅, (z.aux.card:ℝ)≤η*n ∧ (z.blocks.card:ℝ)≤η*n := by
  obtain ⟨B,init⟩ := initial_snapshot q hq
  refine ⟨B,?_⟩
  intro η pos
  obtain ⟨ε,ep,choose⟩ := init η pos
  refine ⟨ε,ep,?_⟩
  filter_upwards [choose] with n work
  intro X fixed legal tiny room
  obtain ⟨A,P,d,ac,pc⟩ := work X legal (by simpa only [degree,empty_subset,filter_true] using tiny)
  simp only [degree,empty_subset,filter_true] at ac pc
  have space : A.card+X.card+fixed.card<n := by exact_mod_cast (by linarith only [ac,room] : (A.card:ℝ)+X.card+fixed.card<n)
  obtain ⟨A',P',z,clean,asize,psize,_,_⟩ := d.evacuate fixed space
  refine ⟨⟨A',P',by simpa using z,by simpa using clean⟩,?_,?_⟩
  · simpa only [asize] using ac
  · simpa only [psize] using pc

theorem retire (z : State q n B original fixed retired) (new : Finset (Face q n))
    (room : z.aux.card+original.card+fixed.card+(retired∪new).card<n) :
    ∃ t : State q n B original fixed (retired∪new), t.aux.card=z.aux.card ∧ t.blocks.card≤z.blocks.card ∧
      (t.blocks \ z.blocks).card≤(new \ retired).card*B := by
  let live := original \ retired
  let lost := live∩new
  let next := original \ (retired∪new)
  let P₀ := Snapshot.kept z.blocks lost
  have eq : live \ lost=next := by ext e;simp only [live,lost,next,mem_sdiff,mem_inter,mem_union];tauto
  have kept : Snapshot q n B next z.aux P₀ := eq ▸ z.snapshot.restrict lost inter_subset_left
  let banned := fixed∪(retired∪new)
  have space : z.aux.card+next.card+banned.card<n := by
    have a : next.card≤original.card := card_le_card sdiff_subset
    have b : banned.card≤fixed.card+(retired∪new).card := card_union_le ..
    omega
  obtain ⟨A,P,w,away,ac,pc,changes,_⟩ := kept.evacuate banned space
  have bill : z.aux∩banned⊆new \ retired := by
    intro e he
    obtain ⟨aux,h⟩ := mem_inter.mp he
    have uncharged := disjoint_left.mp z.avoid aux
    rcases mem_union.mp h with hf|hr
    · exact (uncharged (mem_union_left _ hf)).elim
    · exact mem_sdiff.mpr ⟨(mem_union.mp hr).resolve_left (fun e=>uncharged (mem_union_right _ e)),
        fun old=>uncharged (mem_union_right _ old)⟩
  have sub : P₀⊆z.blocks := filter_subset ..
  refine ⟨⟨A,P,w,away⟩,ac,pc.trans_le (card_le_card sub),?_⟩
  have small : P \ z.blocks⊆P \ P₀ := fun _ h=>mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun old=>(mem_sdiff.mp h).2 (sub old)⟩
  exact (card_le_card small).trans (changes.trans (Nat.mul_le_mul_right _ (card_le_card bill)))

theorem outside (z : State q n B original fixed retired) (Q : Face q n) (hq : Q∈z.blocks) :
    Disjoint (Q.powersetCard 1) retired := by
  apply disjoint_left.mpr
  intro f hf ft
  rcases mem_union.mp (z.snapshot.support Q hq hf) with ha|hx
  · exact disjoint_left.mp z.avoid ha (mem_union_right _ ft)
  · exact (mem_sdiff.mp hx).2 ft

end State
end DesignThresholds.RankOne
