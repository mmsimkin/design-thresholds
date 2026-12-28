module

public import DesignThresholds.PartiteRunTrace

@[expose] public section

/-! Physical all-rank partite completion on the pre-generated arm lists. -/
noncomputable section
namespace DesignThresholds.Switch.Partite.Run.Setup
open Finset Shared ArmLists PartiteLift PartiteLift.Flat Template.TopPlacement Filter
open scoped Classical
set_option synthInstance.maxSize 512
variable {q h n b M : ℕ} {A : Type} [Fintype A] [DecidableEq A] [Zero A]
variable {p : PlacementPlan q h b} {e : Data q (h+1) n A} {z : Setup p e M}

theorem complete_of_count (protect : z.Protected) (s : z.Frame)
    (empty : s.book.log=Register.empty) (bits : s.bits=∅)
    (L : ℕ) (F : Node.Bits q n)
    (few : let J := (Node.machinePolicy z protect).machine
      ((J.exposure M L).count (M*J.faces.card) (Node.active s,fun _=>0) F:ℝ)≤z.φ*(n:ℝ)^(h+1)) :
    z.Complete F := by
  let J := (Node.machinePolicy z protect).machine
  let k := M*J.faces.card
  let out := J.run M L k (Node.active s,fun _=>0) F
  have init : Node.Trace (Node.active s) (fun _=>0) F := by
    intro v eq
    obtain rfl := Node.active.inj eq
    simp [empty,bits,Register.empty,Register.uses]
  have initial : (Node.active s).failures=0 := by simp [Node.failures,empty,Register.failed,Register.empty]
  have traced := Node.trace_run protect L k (Node.active s) (fun _=>0) F F Subset.rfl init
  have count : out.1.failures=(J.exposure M L).count k (Node.active s,fun _=>0) F := by simpa only [initial,Nat.add_zero] using traced.2
  have stop : ¬J.enabled M out.1 out.2 := J.initial_stopped M L (.active s) F
  have tr : Node.Trace out.1 out.2 F := traced.1
  cases eq : out.1 with
  | stopped c high =>
    rw [eq] at count
    exact (high.not_ge ((congrArg (fun x : ℕ=>(x:ℝ)) count).trans_le few)).elim
  | active t =>
    rw [eq] at stop tr
    exact t.complete F (tr t rfl).2 (Node.done_of_stopped protect t out.2 F tr stop)

theorem run_complete_rate (q h M : ℕ) (rq : h+1≤q) (mp : 0<M)
    {α φ : ℝ} (ap : 0<α) (fp : 0<φ) (a : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ (e : Data q (h+1) n A) {b : ℕ} {p : PlacementPlan q h b} (z : Setup p e M),
    z.σ=tolerance e.sw (Nat.succ_pos h) ap → z.φ=φ → z.Protected → z.Local z.initial ∅ →
    2≤(n:ℝ)^(q-(h+1)) →
    (∀g : Fin q→Fin n,(univ.map (order g)).powersetCard (h+1)⊆e.full →
      α*(n:ℝ)^Fintype.card (Fresh q A)≤(Mask.Partite.available e.sw g e.full e.Z e.x).card) →
    ∀{V W : Type} (J : Installation (Physical q n) (Physical q n) V W),J.host=armHost q (h+1) n →
    Bernoulli.prob (J.unread M (listCount n) (fun _=>0)) (((n:ℝ)^(q-(h+1)))⁻¹) (fun F=>¬z.Complete F)≤(n:ℝ)^(-a) := by
  filter_upwards [failure_rate (A:=A) q h M rq mp ap fp a] with n law
  intro e b p z σ φeq protect initial sized base V W J host
  obtain ⟨s,_,empty,bits⟩ := z.start initial protect (φeq ▸ fp.le)
  let P := Node.machinePolicy z protect
  let k := M*(partite q n (h+1)).card
  let L := listCount n
  let pr := ((n:ℝ)^(q-(h+1)))⁻¹
  have tail {τ : ℝ} (P' : Policy z.Node e τ) (same : τ=tolerance e.sw (Nat.succ_pos h) ap) :
      Bernoulli.prob (P'.machine.unread M L (fun _=>0)) pr (fun F=>∃j≤k,
        φ*(n:ℝ)^(h+1)<((P'.machine.exposure M L).count j (Node.active s,fun _=>0) F:ℝ))≤(n:ℝ)^(-a) := by
    subst τ
    exact law e P' (.active s) sized base
  have eq : J.unread M L (fun _=>0)=P.machine.unread M L (fun _=>0) := by
    ext x;simp only [Installation.unread,host,P,Policy.machine]
  change Bernoulli.prob (J.unread M L (fun _=>0)) pr _≤_
  rw [eq]
  have pp : 0≤pr := by dsimp [pr];positivity
  have po : pr≤1 := inv_le_one_of_one_le₀ (by linarith only [sized])
  refine (Bernoulli.prob_mono_event pp po ?_).trans (tail P σ)
  intro F _ bad
  by_contra no
  apply bad
  apply complete_of_count protect s empty bits L F
  rw [φeq]
  exact le_of_not_gt (fun high=>no ⟨k,le_rfl,high⟩)

end DesignThresholds.Switch.Partite.Run.Setup
