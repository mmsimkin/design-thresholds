module

public import DesignThresholds.PartiteRunSetup

@[expose] public section

/-! Closed partite runtime state and projected terminal data. -/
noncomputable section
namespace DesignThresholds.Switch.Partite.Run
open Finset Shared Cascade ReservePattern PartiteLift PartiteLift.Flat Template.TopPlacement
open scoped Classical
set_option synthInstance.maxSize 512
variable {q h n b M : ℕ} {A : Type} [Fintype A] [DecidableEq A] [Zero A]
variable {p : PlacementPlan q h b} {e : Data q (h+1) n A}

abbrev Token (q n : ℕ) := Physical q n×Physical q n
abbrev Point (q n : ℕ) (A : Type) [DecidableEq A] [Zero A] := Visit q A n (Fin q × Fin n)

namespace Setup
variable (z : Setup p e M)
def Complete (F : Finset (ArmLists.Bit (Physical q n) (Physical q n))) : Prop :=
  ∃ R T : Finset (Physical q n), ∃ s : z.Local R T, ∃hist : e.History,
    z.initial⊆R ∧ ∅∉R ∧ (z.D.rule T (RoleHistory.over_on hist z.σ) z.κ z.χ z.η).closed R ∧
    (∀v∈hist.visits,v.faces (h+1)⊆Mask.Partite.vertices e.full e.x) ∧
    ∃ idx : ↥s.tickets ↪ Fin hist.visits.length,∀i,
      univ.map (hist.visits.get (idx i)).g=i.val.2.2 ∧ ∀a : Arm q (h+1),
        (hist.visits.get (idx i)).row e.sw (.inr a)∈F.image (fun v=>v.2.1.2) \ e.Z

structure Frame where
  k : ℕ
  R : Finset (Physical q n)
  T : Finset (Physical q n)
  low : Finset (Physical q n)
  paid : low⊆R
  hist : e.History
  localState : z.Local R T
  tags : Tagged k localState.sites localState.absorber
  book : Account p z.ε k M (ℕ×Point q n A) tags.ids low T
  archive : z.Arc R T hist
  closed : (z.D.rule T (RoleHistory.over_on hist z.σ) z.κ z.χ z.η).closed R
  empty : ∅∉R
  ready : book.log.Ready tags.ids
  exhausted : ∀f,M≤book.log.uses (h+1) f → f∈T
  pred : hist.visits.length≤book.log.attempts.card
  indexed : Register.Indexed book.log hist.visits
  ordered : ∀i∈book.log.attempts,∀j v,book.log.outcome i=some (j,v) → univ.map v.g=i.2.2.2
  bits : Finset (Token q n)
  masked : ∀v∈hist.visits,v.faces (h+1)⊆Mask.Partite.vertices e.full e.x
  arms : ∀v∈hist.visits,∀a : Arm q (h+1),(armFace v.g a,v.row e.sw (.inr a))∈bits ∧ v.row e.sw (.inr a)∉e.Z

namespace Frame
variable {z} (s : z.Frame)
theorem legal {i : Flat.Id q n} (hi : i∈s.tags.ids) : i.2∈s.localState.tickets :=
  by rw [LocalState.tickets,←s.tags.physical];exact mem_image_of_mem Prod.snd hi

theorem root_properties {i : Flat.Id q n} (hi : i∈s.tags.ids) : i.2.2.2∈partite q n q ∧
    i.2.2.2.powersetCard (h+1)⊆e.full ∧ Disjoint (i.2.2.2.powersetCard (h+1)) s.T ∧
    ∀S⊆i.2.2.2,S.card<h+1 → ¬RoleHistory.over_on s.hist z.σ S := by
  have ok := s.localState.ticket_conditions z.rq.le z.serve z.host (Machine.initial_persists s.archive.lower)
    z.forbidden (z.regular.trans (le_of_eq z.full)) s.closed (s.legal hi)
  exact ⟨ok.1,ok.2.1.trans (le_of_eq z.full.symm),ok.2.2⟩

def root {i : Flat.Id q n} (hi : i∈s.tags.ids) : Root e s.hist z.σ := by
  let big := (s.root_properties hi).1
  let g := RankOne.coordinates big
  have eq : univ.map (order g)=i.2.2.2 := RankOne.coordinates_eq big
  refine ⟨g,eq ▸ (s.root_properties hi).2.1,?_⟩
  intro S sub small
  have lo := (s.root_properties hi).2.2.2 S (eq ▸ sub) small
  exact ⟨le_of_not_gt (fun lt=>lo (Or.inl lt)),le_of_not_gt (fun lt=>lo (Or.inr lt))⟩

theorem root_eq {i : Flat.Id q n} (hi : i∈s.tags.ids) : univ.map (order (s.root hi).g)=i.2.2.2 :=
  RankOne.coordinates_eq (s.root_properties hi).1

theorem complete (F : Finset (ArmLists.Bit (Physical q n) (Physical q n))) (sub : s.bits⊆F.image (fun t=>t.2.1))
    (done : s.tags.ids⊆s.book.log.installed s.tags.ids) : z.Complete F := by
  let f : ↥s.tags.ids→↥s.localState.tickets := fun i=>⟨i.val.2,s.legal i.prop⟩
  have bij : Function.Bijective f := by
    constructor
    · intro i j eq; exact Subtype.ext (s.tags.unique i.prop j.prop (congrArg Subtype.val eq))
    · rintro ⟨t,ht⟩
      obtain ⟨i,hi,eq⟩ := mem_image.mp (s.tags.physical.symm ▸ ht : t∈s.tags.ids.image Prod.snd)
      exact ⟨⟨i,hi⟩,Subtype.ext eq⟩
  let g := (Equiv.ofBijective f bij).symm
  obtain ⟨pos,seen⟩ := Register.visit_embedding s.indexed s.tags.ids s.tags.ids done
  refine ⟨s.R,s.T,s.localState,s.hist,Machine.initial_persists s.archive.lower,s.empty,s.closed,s.masked,
    g.toEmbedding.trans pos,?_⟩
  intro i
  have inA := (mem_filter.mp (done (g i).prop)).2.1
  have eq := s.ordered _ inA _ _ (seen (g i))
  have root : (g i).val.2=i.val := congrArg Subtype.val ((Equiv.ofBijective f bij).apply_symm_apply i)
  refine ⟨eq.trans (congrArg (fun t : Flat.Ticket q n=>t.2.2) root),?_⟩
  intro a
  have arm := s.arms _ (List.get_mem s.hist.visits (pos (g i))) a
  obtain ⟨t,ht,hrow⟩ := mem_image.mp (sub arm.1)
  exact mem_sdiff.mpr ⟨mem_image.mpr ⟨t,ht,congrArg Prod.snd hrow⟩,arm.2⟩

end Frame
end Setup
end DesignThresholds.Switch.Partite.Run
