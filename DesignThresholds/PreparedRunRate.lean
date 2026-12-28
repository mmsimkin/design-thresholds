module

public import DesignThresholds.ServicedRun
public import DesignThresholds.MachineSafety
public import DesignThresholds.ClosedSwitchSupply

@[expose] public section

/-! Conditional arm failure estimate on each physically prepared role draw. -/
noncomputable section
namespace DesignThresholds.Switch.Machine.ClosingSetup
open Finset Filter Cascade Shared Template.TopPlacement ReservePattern ReservePattern.OrdinaryDamage Precover
open scoped Classical
variable {A : Type*} [Fintype A] [DecidableEq A] [Zero A]

/-- Conditional arm error on the fixed array. If the global sampled-degree
test passes, every outcome outside the charged rare event is installed.
The service, closure, and final ticket witnesses all use one role draw. -/
theorem prepared_run_bound (h s M : ℕ) (hs : 0<s) (mp : 0<M) {ρ ζ γ α φ : ℝ}
    (dp : 0<ρ) (room : ζ<γ) (tiny : ζ≤terminalBeta (h+1) s ρ) (ap : 0<α) (fp : 0<φ) (a : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ {b lam : ℕ} (D : OrdinaryDamage (h+1+s) h n)
      {p : DynamicPlan (h+1+s) h b} (z : ClosingSetup D p) (e : Data (h+1+s) h n A)
      {O : Set (Site n)} {m : Site n→ℕ} {μ ε ξ low top B : ℝ},
    D.ρ=ρ → 0<lam → Robust.Instance (ordinary n) {univ} (h+1+s) (h+1) lam n ζ O m e.forbidden →
    e.full=plus (h+1) O m lam → D.H⊆ordinary n (h+1) → D.defects=Robust.defects O (ordinary n (h+1)) m lam →
    z.init=initialHoles (ordinary n) O (h+1) → Mask.vertices e.full e.color∪D.defects⊆z.fixed →
    2^h*z.κ≤γ^(h+1+1) → 0≤z.η → z.η≤γ^(h+1+1) → 2*ρ≤γ → ζ+p.cap h*ε+2*μ≤γ →
    Disjoint (Mask.vertices e.full e.color) (D.H∩e.full) →
    (∀ C∈ordinary n h,(degree (Mask.vertices e.full e.color) C:ℝ)≤2*μ*n ∧ (degree (D.H∩e.full) C:ℝ)≤2*ρ*n) →
    (∀ g : Fin (h+1+s) ↪ Fin n,(univ.map g).powersetCard (h+1)⊆e.full →
      α*(n:ℝ)^Fintype.card (Fresh (h+1+s) A)≤(Mask.available e.sw g e.full e.forbidden e.color).card) →
    ¬ordinaryDamageFailure (h+1+s) h n z.κ z.η z.χ ζ ξ D.ρ D.H →
    0<z.κ → 0<z.χ → 0<z.σ → z.σ≤overloadTolerance e.sw ap →
    0≤ξ → 0≤ζ → ζ≤z.κ → 0≤B → 0≤e.D → 0≤e.ν → 0≤e.C →
    (e.N:ℝ)≤(n:ℝ)^(h+1) → e.D≤B*(n:ℝ)^s → 2*p.retirementPrice*((h+1+s).choose (h+1))≤M →
    Archive.lowSum h z.κ*low+(h+1).factorial/(z.κ^h*z.χ)*top<1 →
    Prices p M ε ζ e.ν ξ low top φ (RoleHistory.price e.sw e.C B z.σ) →
    ∀ {original Y blocks : Finset (Site n)} (snap : Snapshot p original Y blocks ε) (R : Finset (Site n))
      (_large : p.order≤n) (pos : 0<ε) (_small : ε≤p.tolerance) (_scale : 1≤ε*n)
      (H : Finset (Fin (Fintype.card (Role e.sw)) × Site n)),
    let J := OrdinarySources.physical e.sw (Mask.ordinaryHost (h+1+s) (h+1) e.full e.forbidden e.color) (filter_subset ..)
    H⊆J.roles → e.sample=OrdinarySources.decoded e.sw H →
    z.Valid (Snapshot.Control.start (W:=Visit (h+1+s) A n) (Z:=Fault n) snap
      (RoleHistory.start e.prepared,(R,(∅ : Finset (Site n)))) e.rq pos.le mp) →
    Bernoulli.prob (J.experiment.unread M (ArmLists.listCount n) (fun _=>0)) (((n:ℝ)^s)⁻¹) (fun F =>
      (∀ f∈ordinary n (h+1),(degree (allInstalled H F) f:ℝ)≤(n:ℝ)^(1/3:ℝ)) ∧
      ¬Nonempty (Installed (h+1+s) (h+1) n ζ γ (terminalBeta (h+1) s ρ) O m e.forbidden (allInstalled H F)))≤(n:ℝ)^(-a) := by
  let q := h+1+s
  let d := q.choose (h+1)
  let c := (α/2)*Real.exp (-2*(d:ℝ))/(1+(d:ℝ)*q)^(d*(q-(h+1)))
  have cp : 0<c := by dsimp [c]; positivity
  filter_upwards [nonrefused_installed (A:=A) h s hs dp room tiny,prefix_rates h M mp cp fp (by norm_num : (0:ℝ)<1) a,
    eventually_ge_atTop (2:ℕ)] with n complete rates hn
  intro b lam D p z e O m μ ε ξ low top B density mult host full rank defects init banned recordRoom damageNN
    damageRoom reserveRoom absorberRoom apart ridge maskCount damage kp χp sp safeOver xp zp zk bp d₀ vp cc slots rate limit
    budget prices original Y blocks snap R large pos small scale H J inRole label valid
  have np : 0<n := by omega
  have one : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have den : (2:ℝ)≤(n:ℝ)^((h+1+s)-(h+1)) := by
    rw [Nat.add_sub_cancel_left]
    exact (Nat.cast_le.mpr hn).trans (le_self_pow₀ one hs.ne')
  have lo : 0≤((n:ℝ)^((h+1+s)-(h+1)))⁻¹ := by positivity
  have hi : ((n:ℝ)^((h+1+s)-(h+1)))⁻¹≤1 := inv_le_one_of_one_le₀ (by linarith only [den])
  have initial : initialHoles (ordinary n) O (h+1)⊆z.init := le_of_eq init.symm
  have origBans : Robust.defects O (ordinary n (h+1)) m lam⊆z.fixed := by rw [←defects];exact subset_union_right.trans banned
  have raw := z.closed_supply e (original:=original) (Y:=Y) (blocks:=blocks) large pos small scale ap safeOver
    host.downward initial origBans (le_of_eq full.symm) maskCount mp (ArmLists.listCount n) den np
  let ctx := (RoleHistory.start e.prepared,(R,(∅ : Finset (Site n))))
  have fail := z.no_refusal_tail (e:=e) large pos small scale J.experiment rfl lo hi cp.le np mp snap ctx
    valid raw rates.1 (fun st well few => (z.protected_state host init defects damage np mp pos.le kp χp sp xp zp
      zk bp d₀ vp cc slots (by simpa only [Nat.add_sub_cancel_left] using rate) limit budget prices st well few).2)
  simp only [Nat.add_sub_cancel_left] at fail lo hi
  apply le_trans _ (fail.trans (by simpa only [one_mul] using rates.2))
  apply Bernoulli.prob_mono_event lo hi
  intro F hF bad
  by_contra no
  push Not at no
  have normal : (z.finalState e large pos small scale snap R mp (ArmLists.listCount n) F).refused=none :=
    no _ le_rfl
  exact bad.2 (complete D z e density mult host full rank defects initial banned recordRoom damageNN damageRoom
    reserveRoom absorberRoom apart ridge snap R large pos small scale mp H F inRole hF label bad.1 valid normal)

end DesignThresholds.Switch.Machine.ClosingSetup
