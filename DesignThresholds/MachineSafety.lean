module

public import DesignThresholds.MachineClosure
public import DesignThresholds.PhysicalCascade

@[expose] public section

/-! The charged last attempt is included when ruling out an empty deletion.
The good set of arm samples is defined on all prefixes of one fixed experiment. -/
noncomputable section
namespace DesignThresholds.Switch.Machine.ClosingSetup
open Finset Filter Cascade ReservePattern ReservePattern.OrdinaryDamage Template.TopPlacement
open scoped Classical Topology
variable {q h n b M : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Zero A]
variable {D : OrdinaryDamage q h n} {p : DynamicPlan q h b} {e : Data q h n A} (z : ClosingSetup D p)
variable {original Y blocks : Finset (Site n)} {ε : ℝ}
local notation "St" => State e p original Y blocks ε M

/-- Signature of the two scalar conclusions of the installation hierarchy
at the chosen constants. All three arguments represent normalized counts. -/
def Prices (p : DynamicPlan q h b) (M : ℕ) (ε ζ ν ξ low top φ G : ℝ) : Prop :=
  ∀ attempts failed retired : ℝ,failed≤φ →
    attempts≤(2*(h+2:ℕ)*p.lowerPrice)*ε+(2*p.retirementPrice)*failed →
    retired≤failed+attempts*(q.choose (h+1):ℝ)/M →
    ζ+G*(ν+attempts)+ξ≤low ∧ retired≤top

/-- Applies to the state which would first refuse a batch as well as all
successful prefixes. Its T includes all retirements from the latest attempt. -/
theorem protected_state {lam : ℕ} {O : Set (Site n)} {m : Site n→ℕ} {Z : Finset (Site n)}
    {ζ ξ low top φ B : ℝ} (host : Robust.Instance (ordinary n) {univ} q (h+1) lam n ζ O m Z)
    (init : z.init=initialHoles (ordinary n) O (h+1))
    (defects : D.defects=Robust.defects O (ordinary n (h+1)) m lam)
    (good : ¬ordinaryDamageFailure q h n z.κ z.η z.χ ζ ξ D.ρ D.H)
    (np : 0<n) (mp : 0<M) (ep : 0≤ε) (kp : 0<z.κ) (cp : 0<z.χ) (sp : 0<z.σ)
    (xp : 0≤ξ) (zp : 0≤ζ) (zk : ζ≤z.κ) (bb : 0≤B) (dp : 0≤e.D) (vp : 0≤e.ν) (cc : 0≤e.C)
    (slots : (e.N:ℝ)≤(n:ℝ)^(h+1)) (rate : e.D≤B*(n:ℝ)^(q-(h+1)))
    (limit : 2*p.retirementPrice*(q.choose (h+1))≤M)
    (budget : Archive.lowSum h z.κ*low+(h+1).factorial/(z.κ^h*z.χ)*top<1)
    (prices : Prices p M ε ζ e.ν ξ low top φ (RoleHistory.price e.sw e.C B z.σ))
    (st : St) (v : z.Valid st) (few : (st.book.log.failed.card:ℝ)≤φ*(n:ℝ)^(h+1)) :
    ∅∉st.context.2.1 ∧ st.refused=none := by
  have bound := (normalize_account st.book ep np mp limit).2
  have scale : 0<(n:ℝ)^(h+1) := pow_pos (Nat.cast_pos.mpr np) _
  have ret := (div_le_div_of_nonneg_right v.charge scale.le)
  have normalize : (st.context.2.2.card:ℝ)/(n:ℝ)^(h+1) ≤ st.book.log.failed.card/(n:ℝ)^(h+1)+
      st.book.log.attempts.card/(n:ℝ)^(h+1)*(q.choose (h+1):ℝ)/M := by
    apply ret.trans_eq
    field_simp
  obtain ⟨lowBound,topBound⟩ := prices _ _ _ ((div_le_iff₀ scale).mpr few) bound normalize
  have arc : Nonempty (Archive D z.κ z.χ z.η (initialHoles (ordinary n) O (h+1))
      st.context.2.1 st.context.2.2 (st.context.1.over z.σ)) := init ▸ v.archive
  have no := Archive.physical_nonempty st.context.1 host arc.some e.rq np kp cp xp zp zk z.scale
    sp bb dp vp cc (fun t ht => mem_ordinary.mp (mem_filter.mp ht).1) slots rate defects good budget
    (v.aligned.symm ▸ v.count) lowBound topBound
  exact ⟨no,by_contra (fun refused => no (v.stopped refused).2)⟩

/-- The same constants exclude an initial empty deletion before any arm
or template generation is attempted. The role services start with no visits. -/
theorem protected_initial {lam : ℕ} {O : Set (Site n)} {m : Site n→ℕ} {Z : Finset (Site n)}
    {ζ ξ low top φ B : ℝ} (host : Robust.Instance (ordinary n) {univ} q (h+1) lam n ζ O m Z)
    (init : z.init=initialHoles (ordinary n) O (h+1))
    (defects : D.defects=Robust.defects O (ordinary n (h+1)) m lam)
    (good : ¬ordinaryDamageFailure q h n z.κ z.η z.χ ζ ξ D.ρ D.H)
    (np : 0<n) (ep : 0≤ε) (kp : 0<z.κ) (cp : 0<z.χ) (sp : 0<z.σ) (fp : 0≤φ)
    (xp : 0≤ξ) (zp : 0≤ζ) (zk : ζ≤z.κ) (bb : 0≤B) (dp : 0≤e.D) (vp : 0≤e.ν) (cc : 0≤e.C)
    (slots : (e.N:ℝ)≤(n:ℝ)^(h+1)) (rate : e.D≤B*(n:ℝ)^(q-(h+1)))
    (budget : Archive.lowSum h z.κ*low+(h+1).factorial/(z.κ^h*z.χ)*top<1)
    (prices : Prices p M ε ζ e.ν ξ low top φ (RoleHistory.price e.sw e.C B z.σ))
    (R : Finset (Site n)) (a : Archive D z.κ z.χ z.η z.init R ∅ ((RoleHistory.start e.prepared).over z.σ)) :
    ∅∉R := by
  have price : 0≤p.lowerPrice := (show 0≤p.ticketCap from mul_nonneg (Nat.cast_nonneg _)
    (sum_nonneg fun i _ => (p.capPos i).le)).trans (le_max_left ..)
  have base : 0≤(2*(h+2:ℕ)*p.lowerPrice)*ε+(2*p.retirementPrice)*0 := by
    rw [mul_zero,add_zero]; positivity
  obtain ⟨lo,hi⟩ := prices 0 0 0 fp base (by simp)
  have arc : Archive D z.κ z.χ z.η (initialHoles (ordinary n) O (h+1)) R ∅ ((RoleHistory.start e.prepared).over z.σ) :=
    init ▸ a
  apply Archive.physical_nonempty (num:=0) (RoleHistory.start e.prepared) host arc e.rq np kp cp xp zp zk
    z.scale sp bb dp vp cc (fun t ht => mem_ordinary.mp (mem_filter.mp ht).1) slots rate defects good budget (by rfl)
  · simpa using lo
  · simpa using hi

/-- The cutoff is sublinear in the number of physical r-faces at every
fixed positive rank, including r=1. Its tail beats every fixed polynomial. -/
theorem prefix_rates (h M : ℕ) (mp : 0<M) {c φ δ : ℝ} (cp : 0<c) (fp : 0<φ) (dp : 0<δ) (a : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      Snapshot.Control.Policy.cutoff n (h+1) M c≤φ*(n:ℝ)^(h+1) ∧
      Real.exp (-(n:ℝ)^(((h+1:ℕ):ℝ)/2)/(4*M))≤δ*(n:ℝ)^(-a) := by
  let t : ℝ := ((h+1:ℕ):ℝ)/2
  have tp : 0<t := by dsimp only [t]; positivity
  have denom : 0<4*(M:ℝ) := by positivity
  have little := (isLittleO_exp_neg_mul_rpow_atTop (inv_pos.mpr denom) (-a/t)).bound dp
  have grow := (tendsto_rpow_atTop tp).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ArmLists.failure_budget_small cp M (Nat.succ_pos h) fp,grow.eventually little,
    eventually_ge_atTop (1:ℕ)] with n cutoff decay hn
  constructor
  · apply cutoff
    rw [card_ordinary]
    exact_mod_cast Nat.mul_le_mul_left M (Nat.choose_le_pow n (h+1))
  · have np : 0<(n:ℝ) := Nat.cast_pos.mpr hn
    change ‖Real.exp (-(4*(M:ℝ))⁻¹*((n:ℝ)^t))‖≤δ*‖((n:ℝ)^t)^(-a/t)‖ at decay
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Real.rpow_nonneg np.le _) _),←Real.rpow_mul np.le,
      show t*(-a/t)=-a by field_simp] at decay
    convert decay using 2
    dsimp only [t]
    ring

variable (large : p.order≤n) (pos : 0<ε) (small : ε≤p.tolerance) (scale : 1≤ε*n)
local notation "P" => (policy e (z.callback (original:=original) (Y:=Y) (blocks:=blocks) (ε:=ε) (M:=M)))
local notation "machine" => (Snapshot.Control.Policy.machine (P) large pos small scale)

/-- The probability of any refused physical closure, taken over the one
initial source that was fixed before the prepared roles determined the policy. -/
theorem no_refusal_tail {X S : Type*} (fixed : ArmLists.Installation (Site n) (Site n) X S)
    (same : (P).host=fixed.host) {pa c φ : ℝ} (hp : 0≤pa) (hp' : pa≤1) (cp : 0≤c) (np : 0<n) (mp : 0<M)
    (snap : Snapshot p original Y blocks ε) (ctx : e.History × Records n)
    (initial : z.Valid (Snapshot.Control.start snap ctx e.rq pos.le mp))
    (data : (machine).Supply M (ArmLists.listCount n) pa c (fun st _ => z.Valid st))
    (cut : Snapshot.Control.Policy.cutoff n (h+1) M c≤φ*(n:ℝ)^(h+1))
    (safeState : ∀ st : St,z.Valid st → (st.book.log.failed.card:ℝ)≤φ*(n:ℝ)^(h+1) → st.refused=none) :
    Bernoulli.prob (fixed.unread M (ArmLists.listCount n) (fun _ => 0)) pa (fun H =>
      ∃ j≤M*(ordinary n (h+1)).card,((P).stage large pos small scale snap ctx mp H j).refused≠none)≤
      Real.exp (-(n:ℝ)^(((h+1:ℕ):ℝ)/2)/(4*M)) := by
  apply le_trans _ ((P).failed_prefix large pos small scale fixed same hp hp' cp np mp snap ctx data initial)
  apply Bernoulli.prob_mono_event hp hp'
  rintro H _ ⟨j,time,refused⟩
  refine ⟨j,time,le_of_not_gt ?_⟩
  intro few
  exact refused (safeState _ (z.run_valid large pos small scale _ initial mp _ _ j H) (few.le.trans cut))

end DesignThresholds.Switch.Machine.ClosingSetup
