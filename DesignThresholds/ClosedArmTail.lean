module

public import DesignThresholds.ClosedSwitchSupply
public import DesignThresholds.MachineSafety
public import DesignThresholds.OrdinarySources

@[expose] public section

/-! Conditional failure estimate on the pre-generated physical arm sample after
fixing a prepared role draw. -/
noncomputable section
namespace DesignThresholds.Switch.Machine.ClosingSetup
open Finset Filter Cascade ReservePattern ReservePattern.OrdinaryDamage Template.TopPlacement Precover
open scoped Classical

def armRate (q r : ℕ) (α : ℝ) :=
  (α/2)*Real.exp (-2*(q.choose r:ℝ))/(1+(q.choose r:ℝ)*q)^((q.choose r)*(q-r))

theorem armRate_pos {q r : ℕ} {α : ℝ} (hp : 0<α) : 0<armRate q r α := by unfold armRate; positivity

variable {q h n b M : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Zero A]
variable {D : OrdinaryDamage q h n} {p : DynamicPlan q h b} (z : ClosingSetup D p) (e : Data q h n A)
variable {original Y blocks : Finset (Site n)} {ε : ℝ}
variable (large : p.order≤n) (pos : 0<ε) (small : ε≤p.tolerance) (scale : 1≤ε*n)
local notation "P" => (policy e (z.callback (original:=original) (Y:=Y) (blocks:=blocks) (ε:=ε) (M:=M)))
local notation "J" => (OrdinarySources.physical e.sw (Mask.ordinaryHost q (h+1) e.full e.forbidden e.color) (filter_subset ..))

variable {α : ℝ} (hp : 0<α) (cut : z.σ≤overloadTolerance e.sw hp)
variable {O : Set (Site n)} {m : Site n→ℕ} {lam : ℕ}
variable (down : ∀ I∈O,∀ S⊆I,S∈O) (holes : initialHoles (ordinary n) O (h+1)⊆z.init)
variable (defects : Robust.defects O (ordinary n (h+1)) m lam⊆z.fixed) (full : plus (h+1) O m lam⊆e.full)
variable (maskCount : ∀ g : Fin q ↪ Fin n,(univ.map g).powersetCard (h+1)⊆e.full →
    α*(n:ℝ)^Fintype.card (Fresh q A)≤(Mask.available e.sw g e.full e.forbidden e.color).card)
variable (mp : 0<M) (np : 0<n) (sized : 2≤(n:ℝ)^(q-(h+1)))
variable (snap : Snapshot p original Y blocks ε) (R : Finset (Site n))
variable (initial : z.Valid (Snapshot.Control.start snap (RoleHistory.start e.prepared,(R,(∅ : Finset (Site n)))) e.rq pos.le mp))

include hp cut down holes defects full maskCount np sized initial in
/-- One bound on all actual stopped prefixes, uniformly in the valid initial
snapshot, the choice of prepared service draw and its closed lower records. -/
theorem failure_bound :
    Bernoulli.prob ((J).experiment.unread M (ArmLists.listCount n) (fun _=>0)) (((n:ℝ)^(q-(h+1)))⁻¹)
      (fun H => ∃ j≤M*(ordinary n (h+1)).card,
        Snapshot.Control.Policy.cutoff n (h+1) M (armRate q (h+1) α)≤
        ((P).stage large pos small scale snap (RoleHistory.start e.prepared,(R,(∅ : Finset (Site n)))) mp H j).book.log.failed.card)≤Real.exp (-(n:ℝ)^(((h+1:ℕ):ℝ)/2)/(4*M)) := by
  have ready := z.closed_supply (original:=original) (Y:=Y) (blocks:=blocks) e large pos small scale hp cut down holes defects full maskCount mp
    (ArmLists.listCount n) sized np
  apply (P).failed_prefix large pos small scale (J).experiment rfl (by positivity)
    (inv_le_one_of_one_le₀ (by linarith only [sized])) (armRate_pos hp).le np mp snap (RoleHistory.start e.prepared,(R,(∅ : Finset (Site n)))) ready initial

/-- The normalized path condition used in the deterministic cascade. -/
def fewFailures (φ : ℝ) (H : e.Bits) :=
  ∀ j≤M*(ordinary n (h+1)).card,(((P).stage large pos small scale snap (RoleHistory.start e.prepared,(R,(∅ : Finset (Site n)))) mp H j).book.log.failed.card:ℝ)≤φ*(n:ℝ)^(h+1)

include hp cut down holes defects full maskCount np sized initial in
/-- Once the preselected rank/order cutoff and exceptional probability are in
their asymptotic range, the single arm sample satisfies the normalized
simultaneous prefix bound with the displayed exceptional probability. -/
theorem few_failures_bound {φ err : ℝ}
    (normalized : Snapshot.Control.Policy.cutoff n (h+1) M (armRate q (h+1) α)≤φ*(n:ℝ)^(h+1))
    (tail : Real.exp (-(n:ℝ)^(((h+1:ℕ):ℝ)/2)/(4*M))≤err) :
    Bernoulli.prob ((J).experiment.unread M (ArmLists.listCount n) (fun _=>0)) (((n:ℝ)^(q-(h+1)))⁻¹)
      (fun H => ¬z.fewFailures e large pos small scale mp snap R φ H)≤err := by
  apply le_trans _ ((z.failure_bound e large pos small scale hp cut down holes defects full maskCount mp np sized snap R initial).trans tail)
  apply Bernoulli.prob_mono_event (by positivity) (inv_le_one_of_one_le₀ (by linarith only [sized]))
  intro H _ bad
  by_contra no
  apply bad
  intro j hj
  exact (lt_of_not_ge (fun hit => no ⟨j,hj,hit⟩)).le.trans normalized

include initial in
/-- Every stage, including the terminal horizon, is running on a physical
sample meeting the normalized failure condition. The checked archive theorem
supplies protection of valid states in the ordinary application. -/
theorem running_of_fewFailures {φ : ℝ} (F : e.Bits)
    (few : z.fewFailures e large pos small scale mp snap R φ F)
    (protectedState : ∀ st : State e p original Y blocks ε M,z.Valid st →
      (st.book.log.failed.card:ℝ)≤φ*(n:ℝ)^(h+1) → st.refused=none)
    (j : ℕ) (hj : j≤M*(ordinary n (h+1)).card) :
    ((P).stage large pos small scale snap (RoleHistory.start e.prepared,(R,(∅ : Finset (Site n)))) mp F j).refused=none := by
  apply protectedState
  · exact z.run_valid large pos small scale _ initial mp (fun _=>0) (ArmLists.listCount n) j F
  · exact few j hj

end DesignThresholds.Switch.Machine.ClosingSetup
