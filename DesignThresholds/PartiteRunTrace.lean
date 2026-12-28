module

public import DesignThresholds.PartiteRunMachine

@[expose] public section

/-! The run spends exactly the arm bundle assigned to each charged face.
Every recorded arm bit comes from the same physical sample. -/
noncomputable section
namespace DesignThresholds.Switch.Partite.Run.Setup.Node
open Finset Shared Bernoulli ArmLists PartiteLift PartiteLift.Flat Template.TopPlacement
open scoped Classical
set_option synthInstance.maxSize 512
variable {q h n b M : ℕ} {A : Type} [Fintype A] [DecidableEq A] [Zero A]
variable {p : PlacementPlan q h b} {e : Data q (h+1) n A} {z : Setup p e M}

abbrev Bits (q n : ℕ) := Finset (Bit (Physical q n) (Physical q n))
def Trace (s : z.Node) (u : Physical q n→ℕ) (F : Bits q n) :=
  ∀ t : z.Frame,s=.active t → (∀f,u f=t.book.log.uses (h+1) f) ∧ t.bits⊆F.image (fun t=>t.2.1)

theorem step_trace (protect : z.Protected) (s : z.Frame) (i : (Node.active s).Choice)
    (win : Option (↥((Node.active s).root i).options)) {F : Bits q n} {u : Physical q n→ℕ}
    (old : Trace (.active s) u F)
    (sample : ∀f∈win,((Node.active s).root i).code f.val⊆F.image (fun t=>t.2.1)) :
    Trace (step protect (.active s) i win)
      (fun f=>if f∈GenerationOn.roots (h+1) i.val then u f+1 else u f) F := by
  intro t eq
  obtain ⟨cursor,bits⟩ := step_active protect s i win eq
  have prev := old s rfl
  refine ⟨fun f=>by simp only [cursor f,prev.1 f],?_⟩
  rw [bits]
  refine union_subset prev.2 ?_
  cases win with
  | none => exact empty_subset _
  | some f => exact sample f (by simp)

theorem trace_step (protect : z.Protected) (L : ℕ) (s : z.Node) (u : Physical q n→ℕ)
    (K F : Bits q n) (part : K⊆F) (old : Trace s u F) :
    let J := (machinePolicy z protect).machine
    let next := (J.exposure M L).advance (s,u) K
    Trace next.1 next.2 F ∧ next.1.failures=(if (J.exposure M L).fails (s,u) K then 1 else 0)+s.failures := by
  by_cases live : (machinePolicy z protect).machine.enabled M s u
  · simp only [Installation.exposure,live,ite_true,true_and]
    cases s with
    | stopped c high =>
      have eq : (Node.stopped c high : z.Node).pick=none := dite_eq_right (fun ⟨i⟩=>i.elim)
      have no := live.1
      simp [machinePolicy,Policy.machine,eq] at no
    | active s =>
      cases chosen : (Node.active s).pick with
      | none =>
        have no := live.1
        simp [machinePolicy,Policy.machine,chosen] at no
      | some i =>
        let c := (Node.active s).root i
        have spent : (machinePolicy z protect).machine.spend (.active s) u=
            fun f=>if f∈GenerationOn.roots (h+1) i.val then u f+1 else u f := by
          funext f
          simp only [Installation.spend,Policy.machine,machinePolicy,chosen,Option.elim_some,root,s.root_eq]
          rfl
        rw [spent]
        simp only [Policy.machine,machinePolicy,chosen,Option.elim_some]
        cases hit : winner u c.options c.code L K with
        | none =>
          exact ⟨step_trace protect s i none old (by simp),by simpa [Nat.add_comm] using! step_count protect s i none⟩
        | some pair =>
          obtain ⟨l,f⟩ := pair
          have yes := winner_some hit
          have eligible : f∈((Node.active s).root i).options := yes.2.1
          simp only [Policy.next,Option.some_ne_none,ite_false,zero_add]
          rw [dite_eq_left eligible]
          refine ⟨step_trace protect s i (some ⟨f,yes.2.1⟩) old ?_,by simpa using! step_count protect s i (some ⟨f,yes.2.1⟩)⟩
          intro v hv
          obtain rfl : v=⟨f,yes.2.1⟩ := by simpa using hv.symm
          intro x hx
          exact mem_image.mpr ⟨stamp u l x,part (yes.2.2.1 (mem_map_of_mem _ hx)),rfl⟩
  · simp only [Installation.exposure,live,ite_false,false_and,zero_add]
    exact ⟨old,trivial⟩

theorem trace_run (protect : z.Protected) (L j : ℕ) (s : z.Node) (u : Physical q n→ℕ)
    (H F : Bits q n) (sub : H⊆F) (old : Trace s u F) :
    let J := (machinePolicy z protect).machine
    let last := J.run M L j (s,u) H
    Trace last.1 last.2 F ∧ last.1.failures=(J.exposure M L).count j (s,u) H+s.failures := by
  induction j generalizing s u H with
  | zero => exact ⟨old,by simp [Installation.run,Exposure.count]⟩
  | succ j ih =>
    let E := ((machinePolicy z protect).machine.exposure M L)
    let pool := E.pool (s,u)
    let K := H∩pool
    let next := E.advance (s,u) K
    obtain ⟨trace,delta⟩ := trace_step protect L s u K F (inter_subset_left.trans sub) old
    have result := ih next.1 next.2 (H \ pool) (sdiff_subset.trans sub) trace
    refine ⟨result.1,?_⟩
    change ((machinePolicy z protect).machine.run M L j next (H \ pool)).1.failures=_
    rw [result.2,delta]
    change E.count j next (H \ pool)+((if E.fails (s,u) K then 1 else 0)+s.failures)=
      ((if E.fails (s,u) K then 1 else 0)+E.count j next (H \ pool))+s.failures
    omega

theorem done_of_stopped (protect : z.Protected) (s : z.Frame) (u : Physical q n→ℕ)
    (F : Bits q n) (old : Trace (.active s) u F)
    (stopped : ¬(machinePolicy z protect).machine.enabled M (.active s) u) :
    s.tags.ids⊆s.book.log.installed s.tags.ids := by
  intro j hj
  by_contra missed
  have available : Nonempty (Node.active s).Choice := ⟨⟨j,mem_sdiff.mpr ⟨hj,missed⟩⟩⟩
  let i := available.some
  have eq : (Node.active s).pick=some i := dite_eq_left available
  have live := (mem_sdiff.mp i.prop).1
  have ok := s.root_properties live
  apply stopped
  simp only [Installation.enabled,Policy.machine,machinePolicy,eq,Option.elim_some,root,s.root_eq]
  refine ⟨powersetCard_nonempty.mpr (z.rq.le.trans_eq (mem_partite.mp ok.1).1.symm),?_,?_⟩
  · intro f hf
    have down := Bulk.Partite.downward ok.1 (mem_powersetCard.mp hf).1
    simpa only [(mem_powersetCard.mp hf).2] using down
  · intro f hf
    rw [(old s rfl).1 f]
    exact lt_of_not_ge (fun spent=>disjoint_left.mp ok.2.2.1 hf (s.exhausted f spent))

end DesignThresholds.Switch.Partite.Run.Setup.Node
