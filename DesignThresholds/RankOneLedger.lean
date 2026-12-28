module

public import DesignThresholds.RankOneSnapshot

@[expose] public section

/-! Actual attempted q-blocks, failed q-blocks and exhausted singleton list
counters in rank one. A successful block which returns to the current
candidate family can reuse its stored physical visit. -/
noncomputable section
namespace DesignThresholds.RankOne
open Finset Bulk.Partite
open scoped Classical
variable {q n B M : ℕ}

def exhausted (q n M : ℕ) (tried : Finset (Face q n)) :=
  (partite q n 1).filter (fun f=>M≤degree tried f)

def retirements (q n M : ℕ) (tried failed : Finset (Face q n)) :=
  failed.biUnion (powersetCard 1) ∪ exhausted q n M tried

theorem retirements_mono {T T' F F' : Finset (Face q n)} (ts : T⊆T') (fs : F⊆F') :
    retirements q n M T F⊆retirements q n M T' F' := by
  apply union_subset_union (biUnion_subset_biUnion_of_subset_left _ fs)
  intro f h
  exact mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.trans (degree_mono ts f)⟩

theorem retirement_bill (tried failed : Finset (Face q n)) (rank : tried⊆partite q n q)
    (fs : failed⊆tried) :
    (retirements q n M tried failed).card*M ≤ q*failed.card*M+q*tried.card := by
  let ex := exhausted q n M tried
  have hot : ex.card*M≤tried.card*q := by
    apply card_nsmul_le_card_nsmul (r:=fun f Q=>f⊆Q) (s:=ex) (t:=tried) (m:=M) (n:=q)
    · intro f hf
      exact (mem_filter.mp hf).2
    · intro Q hQ
      have sub : ex.bipartiteBelow (fun f U=>f⊆U) Q⊆Q.powersetCard 1 := by
        intro f hf
        obtain ⟨fex,below⟩ := mem_filter.mp hf
        exact mem_powersetCard.mpr ⟨below,(mem_partite.mp (mem_filter.mp fex).1).1⟩
      exact (card_le_card sub).trans (by rw [card_powersetCard,(mem_partite.mp (rank hQ)).1,Nat.choose_one_right])
  have bad : (failed.biUnion (powersetCard 1)).card ≤ failed.card*q :=
    card_biUnion_le_card_mul _ _ _ (fun Q hf=>by rw [card_powersetCard,(mem_partite.mp (rank (fs hf))).1,Nat.choose_one_right])
  have combined := Nat.mul_le_mul_right M ((card_union_le ..).trans (Nat.add_le_add_right bad ex.card))
  change _≤(failed.card*q+ex.card)*M at combined
  rw [Nat.add_mul] at combined
  exact combined.trans (by simpa [Nat.mul_comm] using Nat.add_le_add_left hot (failed.card*q*M))

structure Ledger (q n B M initial : ℕ) (X fixed : Finset (Face q n)) where
  tried : Finset (Face q n)
  failed : Finset (Face q n)
  snap : State q n B X fixed (retirements q n M tried failed)
  rank : tried⊆partite q n q
  sub : failed⊆tried
  paid : (tried∪snap.blocks).card≤ initial+B*(retirements q n M tried failed).card

namespace Ledger
variable {initial : ℕ} {X fixed : Finset (Face q n)}

def start (z : State q n B X fixed ∅) (mp : 0<M) : Ledger q n B M z.blocks.card X fixed := by
  have eq : retirements q n M ∅ ∅=∅ := by simp [retirements,exhausted,degree,mp.ne']
  let st : State q n B X fixed (retirements q n M ∅ ∅) :=
    ⟨z.aux,z.blocks,by simpa only [eq] using z.snapshot,by simpa only [eq] using z.avoid⟩
  refine ⟨∅,∅,st,empty_subset _,empty_subset _,?_⟩
  simp [st,eq]

def pending (a : Ledger q n B M initial X fixed) := a.snap.blocks \ a.tried

theorem failure_gone (a : Ledger q n B M initial X fixed) (hq : 0<q) {Q} (failed : Q∈a.failed) :
    Q∉a.snap.blocks := by
  intro still
  have sz := (mem_partite.mp (a.rank (a.sub failed))).1
  obtain ⟨v,inQ⟩ := card_pos.mp (hq.trans_eq sz.symm)
  have face : {v}∈Q.powersetCard 1 := mem_powersetCard.mpr ⟨singleton_subset_iff.mpr inQ,card_singleton _⟩
  exact disjoint_left.mp (a.snap.outside Q still) face (mem_union_left _ (mem_biUnion.mpr ⟨Q,failed,face⟩))

theorem free (a : Ledger q n B M initial X fixed) {Q f} (current : Q∈a.snap.blocks) (hf : f∈Q.powersetCard 1) :
    degree a.tried f<M := by
  by_contra! high
  have legal := a.snap.snapshot.rank (a.snap.snapshot.support Q current hf)
  exact disjoint_left.mp (a.snap.outside Q current) hf (mem_union_right _ (mem_filter.mpr ⟨legal,high⟩))

theorem attempts_bill (a : Ledger q n B M initial X fixed) (room : 2*B*q≤M) (mp : 0<M) :
    a.tried.card≤2*initial+2*B*q*a.failed.card := by
  have enough : a.tried.card≤ initial+B*(retirements q n M a.tried a.failed).card :=
    (card_le_card subset_union_left).trans a.paid
  have retired := retirement_bill (M:=M) a.tried a.failed a.rank a.sub
  let t := a.tried.card
  let f := a.failed.card
  let v := (retirements q n M a.tried a.failed).card
  change t≤ initial+B*v at enough
  change v*M≤q*f*M+q*t at retired
  change t≤2*initial+2*B*q*f
  have one := Nat.mul_le_mul_right M enough
  have two := Nat.mul_le_mul_left B retired
  have three := Nat.mul_le_mul_right t room
  apply Nat.le_of_mul_le_mul_right _ mp
  nlinarith only [one,two,three]

/-- Process one current block, before exposing any subsequent bundle. The
counter threshold and all failed-root retirements are determined by the
physical attempted sets. -/
theorem advance (a : Ledger q n B M initial X fixed) (Q : Face q n) (pick : Q∈a.pending) (success : Bool) :
    let T := insert Q a.tried
    let F := if success then a.failed else insert Q a.failed
    a.snap.aux.card+X.card+fixed.card+(retirements q n M T F).card<n →
    ∃ b : Ledger q n B M initial X fixed,b.tried=T ∧ b.failed=F ∧ b.snap.aux.card=a.snap.aux.card := by
  intro T F room
  have current := (mem_sdiff.mp pick).1
  have ts : a.tried⊆T := subset_insert ..
  have fs : a.failed⊆F := by dsimp [F];split <;> first | rfl | exact subset_insert ..
  let old := retirements q n M a.tried a.failed
  let new := retirements q n M T F
  have inc : old⊆new := retirements_mono ts fs
  have union : old∪new=new := union_eq_right.mpr inc
  have union' : retirements q n M a.tried a.failed∪new=new := union
  obtain ⟨z,aux,_,change⟩ := a.snap.retire new (by simpa only [union'] using room)
  let next : State q n B X fixed new := { aux:=z.aux, blocks:=z.blocks, snapshot:=by simpa only [union'] using z.snapshot, avoid:=by simpa only [union'] using z.avoid }
  have paid : (T∪next.blocks).card≤ initial+B*new.card := by
    have sub : T∪next.blocks⊆(a.tried∪a.snap.blocks)∪(z.blocks \ a.snap.blocks) := by
      intro x hx
      rcases mem_union.mp hx with tried|live
      · rcases mem_insert.mp tried with rfl|past
        · exact mem_union_left _ (mem_union_right _ current)
        · exact mem_union_left _ (mem_union_left _ past)
      · by_cases was : x∈a.snap.blocks
        · exact mem_union_left _ (mem_union_right _ was)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨live,was⟩)
    have bound := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add a.paid change))
    rw [Nat.mul_comm (new \ old).card,add_assoc,←Nat.mul_add,add_comm old.card,card_sdiff_add_card_eq_card inc] at bound
    exact bound
  have allowed : T⊆partite q n q := insert_subset (a.snap.snapshot.candidates current) a.rank
  have failures : F⊆T := by dsimp [F];split <;> first | exact a.sub.trans ts | exact insert_subset (mem_insert_self ..) (a.sub.trans ts)
  exact ⟨⟨T,F,next,allowed,failures,paid⟩,rfl,rfl,aux⟩

end Ledger
end DesignThresholds.RankOne
