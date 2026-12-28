module

public import DesignThresholds.PartiteRunClose

@[expose] public section

/-! Record the actual result of the chosen partite arm trial and propose
the newly exhausted incidences and failure victim before the next repair. -/
noncomputable section
namespace DesignThresholds.Switch.Partite.Run.Setup.Frame
open Finset Shared Cascade ReservePattern PartiteLift PartiteLift.Flat Template.TopPlacement
open scoped Classical
set_option synthInstance.maxSize 512
variable {q h n b M : ℕ} {A : Type} [Fintype A] [DecidableEq A] [Zero A]
variable {p : PlacementPlan q h b} {e : Data q (h+1) n A} {z : Setup p e M}
variable (s : z.Frame) {i : Flat.Id q n}

structure Reply (s : z.Frame) (i : Flat.Id q n) where
  v : Option (Point q n A)
  hist : e.History
  bits : Finset (Token q n)
  seq : hist.visits=s.hist.visits++v.toList
  grows : s.hist.used⊆hist.used
  loss : s.hist.lost⊆hist.lost
  valid : ∀w∈v,univ.map w.g=i.2.2.2 ∧ w.faces (h+1)⊆Mask.Partite.vertices e.full e.x ∧
    ∀a : Arm q (h+1),(armFace w.g a,w.row e.sw (.inr a))∈bits ∧ w.row e.sw (.inr a)∉e.Z

def miss (i : Flat.Id q n) : Reply s i := ⟨none,s.hist,∅,by simp,Subset.rfl,Subset.rfl,by simp⟩

def hit (hi : i∈s.tags.ids) (f : ↥(s.root hi).options) : Reply s i := by
  let proof := (s.root hi).served f.prop
  let v := proof.choose
  let t := proof.choose_spec.choose
  let cert := proof.choose_spec.choose_spec
  exact ⟨some v,t,(s.root hi).code f.val,cert.2.2.2.2.1,cert.2.2.2.2.2.2.1,cert.2.2.2.2.2.2.2,by
    intro w mem
    obtain rfl : w=v := by simpa using mem.symm
    exact ⟨cert.1 ▸ s.root_eq hi,cert.2.2.1,cert.2.2.2.1⟩⟩

def victim (hi : i∈s.tags.ids) : Physical q n :=
  (powersetCard_nonempty.mpr (z.rq.le.trans_eq (mem_partite.mp (s.root_properties hi).1).1.symm)).choose

theorem victim_mem (hi : i∈s.tags.ids) : s.victim hi∈GenerationOn.roots (h+1) i :=
  (powersetCard_nonempty.mpr (z.rq.le.trans_eq (mem_partite.mp (s.root_properties hi).1).1.symm)).choose_spec

def registerResult (r : Reply s i) := r.v.map (fun w=>(s.hist.visits.length,w))

def queued (hi : i∈s.book.log.pending s.tags.ids) (r : Reply s i) : z.Pending := by
  have live := (mem_sdiff.mp hi).1
  have unused := s.book.log.pending_fresh s.ready hi
  let f := s.victim live
  have victim : f∈GenerationOn.roots (h+1) i := s.victim_mem live
  let out := s.registerResult r
  let ret := s.book.log.retireNow (h+1) M i out f
  let legal := s.root_properties live
  have rk := (mem_partite.mp legal.1).1
  let book := s.book.note live unused rk out f
  have subRet : ret⊆GenerationOn.roots (h+1) i := s.book.log.retire_faces out f (fun _=>victim)
  refine ⟨s.k,s.R,s.T,s.low,ret,s.paid,s.localState,s.tags,book,s.hist,r.hist,s.archive,
    RoleHistory.over_on_mono _ _ r.grows r.loss _,legal.2.2.1.symm.mono_right subRet,
    fun _ hf=>(mem_powersetCard.mp (subRet hf)).2,fun f hf=>s.book.log.retire_reason out _ hf,
    s.book.proposed z.mp live unused rk out f,?_,?_,?_,?_,?_,s.bits∪r.bits,?_,?_⟩
  · intro j failed present
    change j∈(s.book.log.record i out f).failed at failed
    rw [s.book.log.failed_record unused] at failed
    by_cases none : out=none
    · rw [none] at failed
      rcases mem_insert.mp failed with eq|old
      · exact ⟨f,eq ▸ victim,mem_union_right _ (by change f∈s.book.log.retireNow (h+1) M i out f;rw [none];exact s.book.log.victim_retired ..)⟩
      · exact (disjoint_left.mp s.ready present old).elim
    · simp [Option.isNone_iff_eq_none,none] at failed
      exact (disjoint_left.mp s.ready present failed).elim
  · intro g spent
    by_cases root : g∈GenerationOn.roots (h+1) i
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨root,spent⟩))
    · change M≤(s.book.log.record i out f).uses (h+1) g at spent
      rw [s.book.log.uses_record_on unused,ite_eq_right root] at spent
      exact mem_union_left _ (s.exhausted g spent)
  · rw [r.seq,List.length_append]
    change _≤(insert i s.book.log.attempts).card
    rw [card_insert_of_notMem unused]
    have old := s.pred
    cases r.v <;> simp <;> omega
  · rw [r.seq]
    exact Register.indexed_record s.indexed unused r.v f
  · intro j hj k w eq
    rcases mem_insert.mp hj with same|old
    · subst j
      change Function.update s.book.log.outcome i out i=some (k,w) at eq
      rw [Function.update_self] at eq
      obtain ⟨v,hv,eq'⟩ := Option.map_eq_some_iff.mp eq
      have same : v=w := congrArg Prod.snd eq'
      exact same ▸ (r.valid v hv).1
    · have ne : j≠i := fun eq=>unused (eq ▸ old)
      exact s.ordered j old k w ((s.book.log.old_witness out f ne) ▸ eq)
  · intro w present;rw [r.seq] at present
    exact (List.mem_append.mp present).elim (s.masked w) (fun hw=>(r.valid w (by simpa using hw)).2.1)
  · intro w present a;rw [r.seq] at present
    rcases List.mem_append.mp present with old|new
    · exact (s.arms w old a).imp_left (mem_union_left _)
    · exact ((r.valid w (by simpa using new)).2.2 a).imp_left (mem_union_right _)

end DesignThresholds.Switch.Partite.Run.Setup.Frame
