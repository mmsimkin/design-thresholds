module

public import DesignThresholds.PartiteTicketPrices
public import DesignThresholds.VisitIndex

@[expose] public section

/-! Partite attempted-generation counts, with persistent charges for
cancelled tickets as well as the last unpublished repair batch. -/
noncomputable section
namespace DesignThresholds.PartiteLift.Flat
open Finset Template.TopPlacement Cascade
open scoped Classical
variable {q h n m k M : ℕ} {p : PlacementPlan q h m} {ε : ℝ} {W : Type*}
variable {active : Finset (Id q n)} {lower retired : Finset (Physical q n)}

structure Account (p : PlacementPlan q h m) (ε : ℝ) (k M : ℕ) (W : Type*) (active : Finset (Id q n))
    (lower retired : Finset (Physical q n)) where
  log : Register n W (Fin q×Fin n)
  issued : Finset (Id q n)
  live : active⊆issued
  tried : log.attempts⊆issued
  age : ∀i∈issued,i.1≤k
  uniform : ∀i∈log.attempts,i.2.2.2.card=q
  low_rank : ∀S∈lower,S.card≤h
  reason : ∀f∈retired,f∈log.failedFaces ∨ M≤log.uses (h+1) f
  cost : (issued.card:ℝ)≤p.lowPrice*ε*(n:ℝ)^(h+1)+
    (∑S∈lower,p.lowPrice*ε*(n:ℝ)^(h+1-S.card))+retired.card*p.retPrice

namespace Account
def start {sites : Finset (Physical q n)} {d : Physical q n→AbsData q n}
    (cap : ((tickets sites d).card:ℝ)≤p.lowPrice*ε*(n:ℝ)^(h+1)) :
    Account p ε 0 M W (Tagged.start sites d).ids ∅ ∅ where
  log := Register.empty
  issued := (Tagged.start sites d).ids
  live := Subset.rfl
  tried := empty_subset _
  age := (Tagged.start sites d).age
  uniform := by simp [Register.empty]
  low_rank := by simp
  reason := by simp
  cost := by simpa [Tagged.start,card_image_of_injective _ (Prod.mk_right_injective 0)] using cap

variable (a : Account p ε k M W active lower retired)
def note {i : Id q n} (live : i∈active) (fresh : i∉a.log.attempts) (rank : i.2.2.2.card=q)
    (out : Option W) (v : Physical q n) : Account p ε k M W active lower retired where
  log := a.log.record i out v
  issued := a.issued
  live := a.live
  tried := insert_subset (a.live live) a.tried
  age := a.age
  uniform := by intro j hj;exact (mem_insert.mp hj).elim (fun eq=>eq ▸ rank) (a.uniform j)
  low_rank := a.low_rank
  reason := by
    intro f hf
    rcases a.reason f hf with failed|spent
    · exact Or.inl (a.log.failure_carry fresh out v failed)
    · right
      rw [a.log.uses_record_on fresh out v f]
      split <;> omega
  cost := a.cost

theorem charge (mp : 0<M) :
    (retired.card:ℝ)≤a.log.failed.card+a.log.attempts.card*(q.choose (h+1):ℝ)/M := by
  apply retirement_charge a.log.attempts a.log.failed (GenerationOn.roots (h+1)) a.log.victim retired (Nat.cast_pos.mpr mp)
  · intro i hi;rw [GenerationOn.roots,card_powersetCard,a.uniform i hi]
  · intro f hf;exact (a.reason f hf).imp_right Nat.cast_le.mpr

theorem proposed (mp : 0<M) {i : Id q n} (live : i∈active) (fresh : i∉a.log.attempts) (rank : i.2.2.2.card=q)
    (out : Option W) (v : Physical q n) :
    let next := a.log.record i out v
    ((retired∪a.log.retireNow (h+1) M i out v).card:ℝ)≤next.failed.card+next.attempts.card*(q.choose (h+1):ℝ)/M := by
  let b := a.note live fresh rank out v
  apply retirement_charge b.log.attempts b.log.failed (GenerationOn.roots (h+1)) b.log.victim _ (Nat.cast_pos.mpr mp)
  · intro j hj;rw [GenerationOn.roots,card_powersetCard,b.uniform j hj]
  · intro f hf
    have causes : f∈b.log.failedFaces ∨ M≤b.log.uses (h+1) f :=
      (mem_union.mp hf).elim (b.reason f) (fun now=>a.log.retire_reason out v now)
    exact causes.imp_right Nat.cast_le.mpr

theorem attempts (qp : 0<q) (ep : 0≤ε) (mp : 0<M) (limit : 2*p.retPrice*(q.choose (h+1))≤M) :
    (a.log.attempts.card:ℝ)≤2*(p.basePrice*ε*(n:ℝ)^(h+1)+p.retPrice*a.log.failed.card) := by
  apply attempt_bound a.log.attempts a.log.failed (GenerationOn.roots (h+1)) a.log.victim retired a.issued id
    (Nat.cast_pos.mpr mp) p.ret_nonneg _ _ (fun _ hi=>a.tried hi) Function.injective_id.injOn _ limit
  · intro i hi;rw [GenerationOn.roots,card_powersetCard,a.uniform i hi]
  · intro f hf;exact (a.reason f hf).imp_right Nat.cast_le.mpr
  · have total := p.all_lower qp ep lower a.low_rank
    dsimp only [PlacementPlan.basePrice]
    linarith only [a.cost,total]

def advance (next : Finset (Id q n)) (edits newT : Finset (Physical q n)) (old : Disjoint lower edits)
    (valid : ∀S∈edits,S.card≤h) (away : Disjoint retired newT)
    (cause : ∀f∈newT,f∈a.log.failedFaces ∨ M≤a.log.uses (h+1) f) (age' : ∀i∈next,i.1≤k+1)
    (bill : ((next \ active).card:ℝ)≤(∑S∈edits,p.lowPrice*ε*(n:ℝ)^(h+1-S.card))+newT.card*p.retPrice) :
    Account p ε (k+1) M W next (lower∪edits) (retired∪newT) where
  log := a.log
  issued := a.issued∪next
  live := subset_union_right
  tried := a.tried.trans subset_union_left
  age := fun _ hi=>(mem_union.mp hi).elim (fun h=>(a.age _ h).trans (Nat.le_succ _)) (age' _)
  uniform := a.uniform
  low_rank := fun S hs=>(mem_union.mp hs).elim (a.low_rank S) (valid S)
  reason := fun f hf=>(mem_union.mp hf).elim (a.reason f) (cause f)
  cost := by
    have inc : a.issued∪next⊆a.issued∪(next \ active) := by
      intro i hi
      rcases mem_union.mp hi with h|h
      · exact mem_union_left _ h
      · by_cases mem : i∈active
        · exact mem_union_left _ (a.live mem)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨h,mem⟩)
    have count := Nat.cast_le (α:=ℝ).mpr ((card_le_card inc).trans (card_union_le ..))
    rw [Nat.cast_add] at count
    rw [sum_union old,card_union_of_disjoint away,Nat.cast_add]
    linarith only [count,a.cost,bill]

theorem batch_price {drops newT : Finset (Physical q n)} (sizes : ∀C∈drops,C.card≤h) (ep : 0≤ε)
    {v : ℝ} (bill : v ≤ (2*p.b) * ((∑ C∈drops,(((h+1:ℕ)*p.K*q^h+(p.A*m+p.absL C.card))*ε*(n:ℝ)^(h+1-C.card)))+
              newT.card*(m+1:ℕ))) :
    v≤(∑S∈drops,p.lowPrice*ε*(n:ℝ)^(h+1-S.card))+newT.card*p.retPrice := by
  apply bill.trans
  rw [mul_add,mul_sum]
  apply add_le_add
  · apply sum_le_sum
    intro S hs
    have price := p.lower_rates S.card (sizes S hs)
    push_cast at price
    have bound := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right price ep) (pow_nonneg (Nat.cast_nonneg n (α:=ℝ)) (h+1-S.card))
    push_cast;linarith only [bound]
  · dsimp only [PlacementPlan.retPrice];push_cast;ring_nf;exact le_rfl

end Account
end DesignThresholds.PartiteLift.Flat
