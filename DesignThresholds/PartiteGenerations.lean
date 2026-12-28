module

public import DesignThresholds.PartiteFlatTransport

@[expose] public section

/-! Retained partite tickets preserve their installation epoch. Replacements
of the same physical block at a rebuilt site receive the new epoch. -/
noncomputable section
namespace DesignThresholds.PartiteLift.Flat
open Finset
open scoped Classical
variable {q n b k : ℕ} {sites next kept : Finset (Physical q n)} {d d' : Physical q n→AbsData q n}
abbrev Id (q n : ℕ) := ℕ×Ticket q n

structure Tagged (k : ℕ) (sites : Finset (Physical q n)) (d : Physical q n→AbsData q n) where
  ids : Finset (Id q n)
  physical : ids.image Prod.snd=tickets sites d
  unique : Set.InjOn Prod.snd (ids : Set (Id q n))
  age : ∀i∈ids,i.1≤k

def Tagged.start (sites : Finset (Physical q n)) (d : Physical q n→AbsData q n) : Tagged 0 sites d where
  ids := (tickets sites d).image (Prod.mk 0)
  physical := by simp [image_image,Function.comp_def]
  unique := by
    rintro i hi j hj eq
    obtain ⟨u,_,rfl⟩ := mem_image.mp hi
    obtain ⟨v,_,rfl⟩ := mem_image.mp hj
    exact congrArg (Prod.mk 0) eq
  age := by rintro i hi;obtain ⟨_,_,rfl⟩ := mem_image.mp hi;exact le_rfl

theorem issuance (prev : kept⊆sites) (after : kept⊆next) (unchanged : ∀S∈kept,d' S=d S)
    {t : Ticket q n} : t∈tickets next d' ↔ t∈tickets (next \ kept) d' ∨ t.1∈kept ∧ t∈tickets sites d := by
  obtain ⟨S,bit,Q⟩ := t
  simp only [mem_tickets,mem_sdiff]
  by_cases stay : S∈kept
  · simp [unchanged S stay,stay,prev stay,after stay]
  · simp [stay]

theorem ticket_card (sites : Finset (Physical q n)) (d : Physical q n→AbsData q n)
    (cost : ∀S∈sites,(d S).on.card≤b ∧ (d S).off.card≤b) :
    (tickets sites d).card ≤ sites.card*(2*b) := by
  apply card_biUnion_le_card_mul
  intro S hs
  have small (bit : Bool) : ((if bit then (d S).on else (d S).off).image (fun Q=>(S,bit,Q))).card≤b :=
    card_image_le.trans (by cases bit <;> first | exact (cost S hs).1 | exact (cost S hs).2)
  simpa using card_biUnion_le_card_mul (univ : Finset Bool) _ b (fun bit _=>small bit)

namespace Tagged
variable (z : Tagged k sites d) (prev : kept⊆sites) (after : kept⊆next) (unchanged : ∀S∈kept,d' S=d S)

def carry := z.ids.filter (fun i=>i.2.1∈kept)
def born (k : ℕ) (kept next : Finset (Physical q n)) (d' : Physical q n→AbsData q n) :=
  (tickets (next \ kept) d').image (Prod.mk (k+1))

def repair : Tagged (k+1) next d' where
  ids := z.carry (kept:=kept) ∪ born k kept next d'
  physical := by
    ext t
    rw [issuance prev after unchanged]
    constructor
    · intro h
      obtain ⟨⟨j,t⟩,mem,rfl⟩ := mem_image.mp h
      rcases mem_union.mp mem with keep|new
      · exact Or.inr ⟨(mem_filter.mp keep).2,z.physical ▸ mem_image_of_mem Prod.snd (mem_filter.mp keep).1⟩
      · obtain ⟨t',ht',eq⟩ := mem_image.mp new;exact Or.inl (congrArg Prod.snd eq ▸ ht')
    · rintro (new|⟨stay,old⟩)
      · exact mem_image.mpr ⟨(k+1,t),mem_union_right _ (mem_image_of_mem _ new),rfl⟩
      · rw [←z.physical] at old
        obtain ⟨i,hi,eq⟩ := mem_image.mp old
        exact mem_image.mpr ⟨i,mem_union_left _ (mem_filter.mpr ⟨hi,eq ▸ stay⟩),eq⟩
  unique := by
    intro i hi j hj eq
    have separate {a z' : Id q n} (c : a∈z.carry (kept:=kept)) (birth : z'∈born k kept next d') (same : a.2=z'.2) : False := by
      obtain ⟨⟨s,bit,Q⟩,ht,rfl⟩ := mem_image.mp birth
      exact (mem_sdiff.mp (mem_tickets.mp ht).1).2 (show s∈kept by have e : a.2.1=s := congrArg Prod.fst same;exact e ▸ (mem_filter.mp c).2)
    rcases mem_union.mp hi with ki|ni <;> rcases mem_union.mp hj with kj|nj
    · exact z.unique (mem_filter.mp ki).1 (mem_filter.mp kj).1 eq
    · exact (separate ki nj eq).elim
    · exact (separate kj ni eq.symm).elim
    · obtain ⟨a,_,rfl⟩ := mem_image.mp ni;obtain ⟨b,_,rfl⟩ := mem_image.mp nj;exact congrArg (Prod.mk (k+1)) eq
  age := by
    intro i hi
    rcases mem_union.mp hi with old|new
    · exact (z.age i (mem_filter.mp old).1).trans (Nat.le_succ _)
    · obtain ⟨_,_,rfl⟩ := mem_image.mp new;exact le_rfl

theorem old_iff {i : Id q n} (old : i.1≤k) :
    i∈(z.repair prev after unchanged).ids ↔ i∈z.ids ∧ i.2.1∈kept := by
  constructor
  · intro hi
    rcases mem_union.mp hi with kept|birth
    · exact mem_filter.mp kept
    · obtain ⟨_,_,rfl⟩ := mem_image.mp birth
      exact (Nat.not_succ_le_self _ old).elim
  · exact fun hi=>mem_union_left _ (mem_filter.mpr hi)

theorem repair_charge (cost : ∀S∈next,(d' S).on.card≤b ∧ (d' S).off.card≤b) :
    ((z.repair prev after unchanged).ids \ z.ids).card≤(next \ kept).card*(2*b) := by
  apply (card_le_card (t:=born k kept next d') ?_).trans (card_image_le.trans (ticket_card _ d' (fun S hs=>cost S (mem_sdiff.mp hs).1)))
  intro i hi
  exact (mem_union.mp (mem_sdiff.mp hi).1).resolve_left (fun old=>(mem_sdiff.mp hi).2 (mem_filter.mp old).1)

end Tagged
end DesignThresholds.PartiteLift.Flat
