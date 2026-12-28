module

public import DesignThresholds.RankOneArmMachine

@[expose] public section

/-! Realized arm histories. Every successful physical root keeps its
part-respecting visit and its arms in the one pre-generated sample. The
per-face counters equal the number of distinct attempted physical roots. -/
noncomputable section
namespace DesignThresholds.RankOne.ArmState
open Finset Bulk.Partite Shared Switch ArmLists
open scoped Classical
set_option synthInstance.maxSize 512
variable {q n B M initial : ℕ} {A : Type} [Fintype A] [DecidableEq A] [Zero A] {e : ArmData q n A}
variable {X fixed : Finset (Face q n)} {σ : ℝ}
abbrev Bits (q n : ℕ) := Finset (Bit (Face q n) (Face q n))

def Saved (v : Visit q A n (Vertex q n)) (Q : Face q n) (F : Bits q n) (e : ArmData q n A) :=
  univ.map v.g=Q ∧ ∀a : Arm q 1,v.row e.sw (.inr a)∈F.image (fun z=>z.2.1.2) \ e.Z

structure Trace (s : ArmState e B M initial X fixed) (u : Face q n→ℕ) (F : Bits q n) (auxiliary : ℕ) : Prop where
  cursor : ∀f∈partite q n 1,u f=degree s.ledger.tried f
  visits : s.history.visits.length ≤ s.ledger.tried.card
  mask : ∀v∈s.history.visits,v.faces 1⊆Mask.Partite.vertices e.full e.x
  saved : ∀Q∈s.ledger.tried \ s.ledger.failed, ∃v∈s.history.visits,Saved v Q F e
  aux : s.ledger.snap.aux.card=auxiliary

def start (e : ArmData q n A) (z : State q n B X fixed ∅) (mp : 0<M) :
    ArmState e B M z.blocks.card X fixed :=
  ⟨Ledger.start z mp,ServiceTrace.start e.draw (fun v : Visit q A n (Vertex q n)=>v.faces 1) (fun v i=>v.block i)⟩

theorem trace_start (z : State q n B X fixed ∅) (mp : 0<M) (F : Bits q n) :
    Trace (start e z mp) (fun _=>0) F z.aux.card := by
  refine ⟨fun _ _=>by simp [start,Ledger.start,degree],by simp [start,Ledger.start,ServiceTrace.start],
    by simp [start,ServiceTrace.start],by simp [start,Ledger.start],rfl⟩

namespace Choice
variable {s : ArmState e B M initial X fixed} (c : s.Choice σ) {u : Face q n→ℕ} {F : Bits q n} {auxiliary : ℕ}
def bump (u : Face q n→ℕ) (f : Face q n) := if f∈c.Q.powersetCard 1 then u f+1 else u f

private theorem cursor_next (old : Trace s u F auxiliary) (b : Bool) :
    ∀f∈partite q n 1,c.bump u f=degree (c.nextLedger b).tried f := by
  intro f hf
  rw [(c.ledger_spec b).1]
  have size := (mem_partite.mp hf).1
  have fresh := (mem_sdiff.mp c.pending).2
  simp only [bump,degree,filter_insert,mem_powersetCard,size,and_true,old.cursor f hf]
  by_cases inc : f⊆c.Q
  · rw [ite_eq_left inc,ite_eq_left inc,card_insert_of_notMem (fun h=>fresh (mem_filter.mp h).1)]
  · rw [ite_eq_right inc,ite_eq_right inc]

theorem trace_none (old : Trace s u F auxiliary) : Trace (c.next none) (c.bump u) F auxiliary ∧
    (c.next none).ledger.failed.card=s.ledger.failed.card+1 := by
  obtain ⟨tried,failed,aux⟩ := c.ledger_spec false
  simp only [Bool.false_eq_true,ite_false] at failed
  have fresh := (mem_sdiff.mp c.pending).2
  have freshF : c.Q∉s.ledger.failed := fun h=>fresh (s.ledger.sub h)
  change Trace ⟨c.nextLedger false,s.history⟩ (c.bump u) F auxiliary ∧ (c.nextLedger false).failed.card=_
  refine ⟨⟨c.cursor_next old false,?_,old.mask,?_,aux.trans old.aux⟩,by rw [failed,card_insert_of_notMem freshF]⟩
  · exact old.visits.trans (Nat.le_of_lt (by rw [tried,card_insert_of_notMem fresh];omega))
  · intro Q hQ
    change Q∈(c.nextLedger false).tried \ (c.nextLedger false).failed at hQ
    rw [tried,failed] at hQ
    apply old.saved Q
    obtain ⟨used,ok⟩ := mem_sdiff.mp hQ
    exact mem_sdiff.mpr ⟨(mem_insert.mp used).resolve_left (fun eq=>ok (eq ▸ mem_insert_self ..)),
      fun h=>ok (mem_insert_of_mem h)⟩

theorem trace_some (old : Trace s u F auxiliary) {l f} (yes : f∈c.options)
    (bits : (c.code f).map (stamp u l)⊆F) :
    Trace (c.next (some (l,f))) (c.bump u) F auxiliary ∧
      (c.next (some (l,f))).ledger.failed.card=s.ledger.failed.card := by
  let v := (c.accepted yes).choose
  let t := (c.accepted yes).choose_spec.choose
  have spec := (c.accepted yes).choose_spec.choose_spec
  change v.g=_ ∧ _ ∧ v.faces 1⊆_ ∧ _ ∧ t.visits=s.history.visits++[v] ∧ _ at spec
  obtain ⟨root,_,mask,arms,append,_⟩ := spec
  have sav : Saved v c.Q F e := by
    refine ⟨(congrArg (fun g=>univ.map g) root).trans c.order_eq,?_⟩
    intro a
    obtain ⟨code,allow⟩ := arms a
    exact mem_sdiff.mpr ⟨mem_image.mpr ⟨_,bits (mem_map_of_mem (stamp u l) code),rfl⟩,allow⟩
  simp only [Choice.next,yes,dite_eq_left]
  change Trace ⟨c.nextLedger true,t⟩ (c.bump u) F auxiliary ∧ (c.nextLedger true).failed.card=_
  obtain ⟨tried,failed,aux⟩ := c.ledger_spec true
  simp only [ite_true] at failed
  have fresh := (mem_sdiff.mp c.pending).2
  refine ⟨⟨c.cursor_next old true,?_,?_,?_,aux.trans old.aux⟩,congrArg card failed⟩
  · change t.visits.length≤(c.nextLedger true).tried.card
    simpa only [append,List.length_append,List.length_singleton,tried,card_insert_of_notMem fresh]
      using Nat.add_le_add_right old.visits 1
  · intro w hw
    change w∈t.visits at hw
    rw [append,List.mem_append] at hw
    exact hw.elim (old.mask w) (fun eq => List.mem_singleton.mp eq ▸ mask)
  · intro Q hQ
    change Q∈(c.nextLedger true).tried \ (c.nextLedger true).failed at hQ
    rw [tried,failed] at hQ
    obtain ⟨used,ok⟩ := mem_sdiff.mp hQ
    change ∃w∈t.visits,_
    rw [append]
    rcases mem_insert.mp used with rfl|past
    · exact ⟨v,List.mem_append_right _ (by simp),sav⟩
    · obtain ⟨w,hw,saved⟩ := old.saved Q (mem_sdiff.mpr ⟨past,ok⟩)
      exact ⟨w,List.mem_append_left _ hw,saved⟩

end Choice

end DesignThresholds.RankOne.ArmState
