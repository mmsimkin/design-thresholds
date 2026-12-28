module

public import DesignThresholds.PartiteRunFrame

@[expose] public section

/-! Commit one proposed batch, including the initial closure. All upper
and lower prices are booked before testing the empty-set obstruction. -/
noncomputable section
namespace DesignThresholds.Switch.Partite.Run.Setup
open Finset Shared Cascade ReservePattern PartiteLift PartiteLift.Flat Template.TopPlacement
open scoped Classical
set_option synthInstance.maxSize 512
variable {q h n b M : ℕ} {A : Type} [Fintype A] [DecidableEq A] [Zero A]
variable {p : PlacementPlan q h b} {e : Data q (h+1) n A} {z : Setup p e M}

structure Pending (z : Setup p e M) where
  k : ℕ
  R : Finset (Physical q n)
  T : Finset (Physical q n)
  low : Finset (Physical q n)
  ret : Finset (Physical q n)
  paid : low⊆R
  s : z.Local R T
  tags : Tagged k s.sites s.absorber
  book : Account p z.ε k M (ℕ×Point q n A) tags.ids low T
  oldHist : e.History
  hist : e.History
  archive : z.Arc R T oldHist
  mono : ∀S,RoleHistory.over_on oldHist z.σ S → RoleHistory.over_on hist z.σ S
  freshRet : Disjoint T ret
  rank : ∀f∈ret,f.card=h+1
  reasons : ∀f∈ret,f∈book.log.failedFaces ∨ M≤book.log.uses (h+1) f
  charge : ((T∪ret).card:ℝ)≤book.log.failed.card+book.log.attempts.card*(q.choose (h+1):ℝ)/M
  banFail : ∀i∈book.log.failed,i∈tags.ids → ∃f∈GenerationOn.roots (h+1) i,f∈T∪ret
  exhausted : ∀f,M≤book.log.uses (h+1) f → f∈T∪ret
  pred : hist.visits.length≤book.log.attempts.card
  indexed : Register.Indexed book.log hist.visits
  ordered : ∀i∈book.log.attempts,∀j v,book.log.outcome i=some (j,v) → univ.map v.g=i.2.2.2
  bits : Finset (Token q n)
  masked : ∀v∈hist.visits,v.faces (h+1)⊆Mask.Partite.vertices e.full e.x
  arms : ∀v∈hist.visits,∀a : Arm q (h+1),(armFace v.g a,v.row e.sw (.inr a))∈bits ∧ v.row e.sw (.inr a)∉e.Z

theorem Pending.close (a : z.Pending) (protect : z.Protected) (few : (a.book.log.failed.card:ℝ)≤z.φ*(n:ℝ)^(h+1)) :
    ∃u : z.Frame,u.hist=a.hist ∧ u.book.log=a.book.log ∧ u.bits=a.bits := by
  obtain ⟨log,R,_,shut,⟨arc⟩,eq,fresh,_,result⟩ := PartiteDamage.closed_tickets a.archive a.s a.tags a.ret
    a.freshRet a.rank (RoleHistory.over_on a.hist z.σ) a.mono z.kn z.lowRoom z.topRoom z.fixedCap z.rq z.large
    z.ep z.scale z.ds z.es
  let drops := (log.map Prod.snd).toFinset
  have empty := protect R (a.T∪a.ret) a.hist a.book.log.attempts.card a.book.log.failed.card arc a.pred few
    (a.book.attempts (Nat.zero_lt_of_lt z.rq) z.ep.le z.mp z.limit) a.charge
  obtain ⟨ranks,t,tags,old,delta⟩ := result.resolve_left empty
  have bill := Account.batch_price (fun C hc=>(ranks C hc).2) z.ep.le delta
  let book := a.book.advance tags.ids drops a.ret (fresh.mono_left a.paid) (fun C hc=>(ranks C hc).2)
    a.freshRet a.reasons tags.age bill
  have nextPaid : a.low∪drops⊆R := eq ▸ union_subset_union a.paid Subset.rfl
  have ready : book.log.Ready tags.ids := by
    apply disjoint_left.mpr
    intro i present fail
    have hi : i∈a.book.log.failed := fail
    have kept := (old i (a.book.age i (a.book.tried (mem_filter.mp hi).1))).mp present
    obtain ⟨f,hf,ret⟩ := a.banFail i hi kept.1
    have current : i.2∈t.tickets := by rw [LocalState.tickets,←tags.physical];exact mem_image_of_mem Prod.snd present
    have ok := t.ticket_conditions z.rq.le z.serve z.host (Machine.initial_persists arc.lower)
      z.forbidden (z.regular.trans (le_of_eq z.full)) shut current
    exact disjoint_left.mp ok.2.2.1 hf ret
  refine ⟨⟨a.k+1,R,a.T∪a.ret,a.low∪drops,nextPaid,a.hist,t,tags,book,arc,shut,empty,ready,a.exhausted,
    a.pred,a.indexed,a.ordered,a.bits,a.masked,a.arms⟩,rfl,rfl,rfl⟩

end DesignThresholds.Switch.Partite.Run.Setup
