module

public import DesignThresholds.RankOneTrace

@[expose] public section

/-! The terminal rank-one ledger is obtained by executing the actual
pre-generated lists. Its failed count agrees with the adaptive exposure,
and completed candidate blocks have injectively indexed saved visits. -/
noncomputable section
namespace DesignThresholds.RankOne.ArmState
open Finset Bulk.Partite Shared Switch ArmLists Bernoulli
open scoped Classical
set_option synthInstance.maxSize 512
variable {q n B M initial : ℕ} {A : Type} [Fintype A] [DecidableEq A] [Zero A] {e : ArmData q n A}
variable {X fixed : Finset (Face q n)} {σ : ℝ}

theorem trace_step (L : ℕ) (s : ArmState e B M initial X fixed) (u : Face q n→ℕ) (K F : Bits q n) (part : K⊆F) {auxiliary : ℕ}
    (old : Trace s u F auxiliary) :
    let next := ((machine e B M initial X fixed σ).exposure M L).advance (s,u) K
    Trace next.1 next.2 F auxiliary ∧ next.1.ledger.failed.card=
      (if ((machine e B M initial X fixed σ).exposure M L).fails (s,u) K then 1 else 0)+s.ledger.failed.card := by
  by_cases live : (machine e B M initial X fixed σ).enabled M s u
  · let win := winner u ((machine e B M initial X fixed σ).options s) ((machine e B M initial X fixed σ).code s) L K
    simp only [Installation.exposure,live,ite_true,true_and]
    cases eq : s.choose σ with
    | none =>
      have h := live.1
      simp [machine,eq] at h
    | some c =>
      have spent : (machine e B M initial X fixed σ).spend s u=c.bump u := by
        funext f
        simp [Installation.spend,machine,eq,Choice.bump]
      rw [spent]
      simp only [machine,eq,Option.elim_some]
      cases hit : winner u c.options c.code L K with
      | none =>
        exact (c.trace_none old).imp_right (fun h=>by simpa [Nat.add_comm] using h)
      | some pair =>
        obtain ⟨l,f⟩ := pair
        have h := winner_some hit
        exact (c.trace_some old h.2.1 (h.2.2.1.trans part)).imp_right (fun h=>by simpa using h)
  · simp only [Installation.exposure,live,ite_false,false_and,zero_add]
    exact ⟨old,trivial⟩

theorem trace_run (L j : ℕ) (s : ArmState e B M initial X fixed) (u : Face q n→ℕ) (H F : Bits q n) (sub : H⊆F)
    {auxiliary : ℕ} (old : Trace s u F auxiliary) :
    let last := (machine e B M initial X fixed σ).run M L j (s,u) H
    Trace last.1 last.2 F auxiliary ∧ last.1.ledger.failed.card=
      ((machine e B M initial X fixed σ).exposure M L).count j (s,u) H+s.ledger.failed.card := by
  induction j generalizing s u H with
  | zero => exact ⟨old,by simp [Installation.run,Exposure.count]⟩
  | succ j ih =>
    let E := (machine e B M initial X fixed σ).exposure M L
    let pool := E.pool (s,u)
    let K := H∩pool
    let next := E.advance (s,u) K
    obtain ⟨trace,delta⟩ := trace_step (σ:=σ) L s u K F (inter_subset_left.trans sub) old
    have result := ih next.1 next.2 (H \ pool) (sdiff_subset.trans sub) trace
    refine ⟨result.1,?_⟩
    change ((machine e B M initial X fixed σ).run M L j next (H \ pool)).1.ledger.failed.card=_
    rw [result.2,delta]
    change E.count j next (H \ pool) + ((if E.fails (s,u) K then 1 else 0)+s.ledger.failed.card) =
      ((if E.fails (s,u) K then 1 else 0)+E.count j next (H \ pool))+s.ledger.failed.card
    omega

theorem done_of_stopped (s : ArmState e B M initial X fixed) (u : Face q n→ℕ) (F : Bits q n) {auxiliary : ℕ}
    (old : Trace s u F auxiliary) (hq : 0<q) (safe : s.safe σ)
    (regular : ∀Q∈s.ledger.pending,Q.powersetCard 1⊆e.full)
    (capacity : ∀Q∈s.ledger.pending,∀ b,s.room Q b)
    (stopped : ¬(machine e B M initial X fixed σ).enabled M s u) :
    s.ledger.snap.blocks⊆s.ledger.tried := by
  intro Q hQ
  by_contra notTried
  have pending : Q∈s.ledger.pending := mem_sdiff.mpr ⟨hQ,notTried⟩
  have existsChoice : Nonempty (s.Choice σ) := ⟨⟨Q,pending,regular Q pending,capacity Q pending,safe⟩⟩
  let c := existsChoice.some
  have eq : s.choose σ=some c := dite_eq_left existsChoice
  apply stopped
  have current := (mem_sdiff.mp c.pending).1
  have legal := s.ledger.snap.snapshot.candidates current
  have sz := (mem_partite.mp legal).1
  have nonempty : (c.Q.powersetCard 1).Nonempty := powersetCard_nonempty.mpr (hq.trans_eq sz.symm)
  simp only [Installation.enabled,machine,eq,Option.elim_some]
  refine ⟨nonempty,fun f hf=>s.ledger.snap.snapshot.rank (s.ledger.snap.snapshot.support c.Q current hf),?_⟩
  intro f hf
  rw [old.cursor f (s.ledger.snap.snapshot.rank (s.ledger.snap.snapshot.support c.Q current hf))]
  exact s.ledger.free current hf

theorem saved_positions {s : ArmState e B M initial X fixed} {u : Face q n→ℕ} {F : Bits q n} {auxiliary : ℕ}
    (old : Trace s u F auxiliary) (hq : 0<q) (done : s.ledger.snap.blocks⊆s.ledger.tried) :
    ∃ idx : ↥s.ledger.snap.blocks ↪ Fin s.history.visits.length,∀ i,Saved (s.history.visits.get (idx i)) i.val F e := by
  have locate (i : ↥s.ledger.snap.blocks) : ∃ j : Fin s.history.visits.length,Saved (s.history.visits.get j) i.val F e := by
    obtain ⟨v,hv,saved⟩ := old.saved i.val (mem_sdiff.mpr ⟨done i.prop,fun bad=>s.ledger.failure_gone hq bad i.prop⟩)
    obtain ⟨j,eq⟩ := List.mem_iff_get.mp hv
    exact ⟨j,eq ▸ saved⟩
  choose pick yes using locate
  exact ⟨⟨pick,fun i j same=>Subtype.ext ((yes i).1.symm.trans (same ▸ (yes j).1))⟩,yes⟩

end DesignThresholds.RankOne.ArmState
