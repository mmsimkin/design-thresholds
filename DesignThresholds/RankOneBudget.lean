module

public import DesignThresholds.RankOnePrices
public import DesignThresholds.RankOneRun
public import DesignThresholds.RankOneCertificate
public import DesignThresholds.MachineSafety
public import DesignThresholds.ClosedArmTail

@[expose] public section

/-! A finite rank-one run at the sharp installation scale. On the single
arm draw all surviving tickets are served. The subpolynomial bundle factor
is included in the checked comparison with the four-source experiment. -/
noncomputable section
namespace DesignThresholds.RankOne
open Finset Bulk.Partite Shared Switch ArmLists Filter
open scoped Classical
set_option synthInstance.maxSize 512
variable {q n B M : ℕ} {A : Type} [Fintype A] [DecidableEq A] [Zero A]

theorem Ledger.current_retired {initial : ℕ} {X fixed : Finset (Face q n)} (a : Ledger q n B M initial X fixed)
    {φ τ χ : ℝ} (mp : 0<M) (fp : 0≤φ) (tp : 0≤τ)
    (fails : (a.failed.card:ℝ)≤φ*n) (tries : (a.tried.card:ℝ)≤τ*n)
    (bill : 2*q*φ+2*q*τ/M≤χ) :
    ((retirements q n M a.tried a.failed).card:ℝ)≤χ*n := by
  have h := Nat.cast_le (α:=ℝ).mpr (retirement_bill (M:=M) a.tried a.failed a.rank a.sub)
  push_cast at h
  have mpos : (0:ℝ)<M := Nat.cast_pos.mpr mp
  have paid := mul_le_mul_of_nonneg_right bill mpos.le
  rw [add_mul,div_mul_cancel₀ _ mpos.ne'] at paid
  have f := mul_le_mul_of_nonneg_left fails (Nat.cast_nonneg q (α:=ℝ))
  have t := mul_le_mul_of_nonneg_left tries (Nat.cast_nonneg q (α:=ℝ))
  apply le_of_mul_le_mul_right (a:= (M:ℝ)) _ mpos
  linarith only [h,mul_le_mul_of_nonneg_right paid (Nat.cast_nonneg n),mul_le_mul_of_nonneg_right f mpos.le,t,
    mul_nonneg (show (0:ℝ)≤q*φ*M by positivity) (Nat.cast_nonneg n),mul_nonneg (show (0:ℝ)≤q*τ by positivity) (Nat.cast_nonneg n)]

theorem run_budget (sw : Pattern q 1 A) {α τ φ θ χ K : ℝ} (ap : 0<α) (tp : 0<τ) (fp : 0<φ)
    (hq : 0<q) (mp : 0<M) (budget : 2*B*q≤M) (rate : 2*θ+2*B*q*φ≤τ)
    (bill : 2*q*φ+2*q*τ/M≤χ) (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (e : ArmData q n A),e.sw=sw →
      0≤e.ν → 0≤e.C → 0≤e.D → (e.N:ℝ)≤n → e.D≤K*(n:ℝ)^(q-1) →
      e.ν+(freshFaces q 1 A).card*τ≤ArmState.tolerance sw ap →
      (Fintype.card (Role sw):ℝ)*(e.ν+e.C*τ)*K≤ArmState.tolerance sw ap →
      2≤(n:ℝ)^(q-1) →
      (∀g : Fin q→Fin n,(univ.map (Switch.Partite.order g)).powersetCard 1⊆e.full →
        α*(n:ℝ)^Fintype.card (Fresh q A)≤(Mask.Partite.available sw g e.full e.Z e.x).card) →
      ∀ X fixed : Finset (Face q n),X⊆e.full →
      (∀f∈partite q n 1,f∉fixed → f∈e.full) →
      θ*n+X.card+fixed.card+χ*n<n →
      ∀ z : State q n B X fixed ∅,(z.aux.card:ℝ)≤θ*n → (z.blocks.card:ℝ)≤θ*n →
      ∀ {V W : Type} (J : Installation (Face q n) (Face q n) V W),J.host=Switch.Partite.armHost q 1 n →
      Bernoulli.prob (J.unread M (listCount n) (fun _=>0)) (((n:ℝ)^(q-1))⁻¹) (fun F=>¬Completed e B M X fixed χ θ F)
        ≤(n:ℝ)^(-a) := by
  let c := Machine.ClosingSetup.armRate q 1 α
  have cp : 0<c := Machine.ClosingSetup.armRate_pos ap
  have cm := Nat.mul_pos mp hq
  obtain ⟨N,large⟩ := exists_nat_ge (max (1/φ) (1/τ))
  filter_upwards [Machine.ClosingSetup.prefix_rates 0 (M*q) cm cp fp (show (0:ℝ)<1 by norm_num) a,
    eventually_ge_atTop (max 1 N)] with n estimate hn
  intro e same vn cn dn slots degreeCap smallUsed smallLost sized supply X fixed full regular space z aux init V W J host
  subst sw
  let σ := ArmState.tolerance e.sw ap
  let D := ArmState.machine e B M z.blocks.card X fixed σ
  let initialSt := ArmState.start e z mp
  let k := M*(partite q n 1).card
  let L := listCount n
  let p := ((n:ℝ)^(q-1))⁻¹
  have np : 0<n := by omega
  have pp : 0≤p := by dsimp [p];positivity
  have hi : p≤1 := inv_le_one_of_one_le₀ (by linarith only [sized])
  have bigF : 1≤φ*n := by rw [mul_comm,←div_le_iff₀ fp];exact (le_max_left ..).trans (large.trans (Nat.cast_le.mpr (by omega : N≤n)))
  have bigT : 1≤τ*n := by rw [mul_comm,←div_le_iff₀ tp];exact (le_max_right ..).trans (large.trans (Nat.cast_le.mpr (by omega : N≤n)))
  have kEq : k=(M*q)*n := by simp [k,card_partite,Nat.mul_assoc]
  have law := ArmState.supply e ap B M z.blocks.card X fixed L np sized supply
  have one : (1:ℝ)≤(M*q:ℕ) := by exact_mod_cast cm
  have tail := D.prefix_bound (r:=1) np one pp hi cp.le law (s:=initialSt) trivial (by
    change (k:ℝ)≤(M*q:ℕ)*(n:ℝ)^1;rw [kEq,Nat.cast_mul,pow_one])
  have pools : J.unread M L (fun _=>0)=D.unread M L (fun _=>0) := by simp only [Installation.unread,host,D,ArmState.machine]
  rw [pools]
  apply le_trans _ (tail.trans (by simpa only [Nat.zero_add,Nat.cast_one,one_mul] using estimate.2))
  apply Bernoulli.prob_mono_event pp hi
  intro F _ failure
  by_contra noHit
  let last := D.run M L k (initialSt,fun _=>0) F
  let s := last.1
  obtain ⟨trace,count⟩ := ArmState.trace_run (σ:=σ) L k initialSt (fun _=>0) F F Subset.rfl (ArmState.trace_start z mp F)
  change ArmState.Trace s last.2 F z.aux.card at trace
  change s.ledger.failed.card=(D.exposure M L).count k (initialSt,fun _=>0) F+0 at count
  rw [add_zero] at count
  have cutoff := estimate.1
  have cardK : (M*q)*(ordinary n (0+1)).card=k := by simp [kEq,card_ordinary]
  change (((M*q)*(ordinary n (0+1)).card:ℕ):ℝ)*Real.exp (-c*listCount n)+(n:ℝ)^((3/4:ℝ)*(0+1:ℕ))≤_ at cutoff
  have fcap : (s.ledger.failed.card:ℝ)≤φ*n := by
    rw [count]
    apply (lt_of_not_ge (fun hi => noHit ⟨k,le_rfl,hi⟩)).le.trans
    simpa only [cardK,Nat.zero_add,Nat.cast_one,pow_one] using! cutoff
  have tcap := s.ledger.attempt_bound mp budget init fcap rate
  have vis := (Nat.cast_le (α:=ℝ).mpr trace.visits).trans tcap
  have safe := s.safe_from_counts hq vn dn cn slots degreeCap vis smallUsed smallLost
  have fees := s.ledger.current_retired mp fp.le tp.le fcap tcap bill
  have done := ArmState.done_of_stopped s last.2 F trace hq safe (fun Q pending f hf => by
    have own := s.ledger.snap.snapshot.support Q (mem_sdiff.mp pending).1 hf
    rcases mem_union.mp own with aux'|live
    · exact regular f (s.ledger.snap.snapshot.rank (mem_union_left _ aux')) (fun ban=>disjoint_left.mp s.ledger.snap.avoid aux' (mem_union_left _ ban))
    · exact full (mem_sdiff.mp live).1) (fun Q pending ok => by
    have cost := s.ledger.next_retired mp bigF bigT fcap tcap bill Q pending ok
    have auxBound : (s.ledger.snap.aux.card:ℝ)≤θ*n := by rw [trace.aux];exact aux
    have room : (s.ledger.snap.aux.card:ℝ)+X.card+fixed.card+
        (retirements q n M (insert Q s.ledger.tried) (if ok then s.ledger.failed else insert Q s.ledger.failed)).card<n := by
      linarith only [auxBound,cost,space]
    exact_mod_cast room) (D.initial_stopped M L initialSt F)
  exact failure ⟨_,s,fees,(show (s.ledger.snap.aux.card:ℝ)≤θ*n by rw [trace.aux];exact aux),trace.mask,ArmState.saved_positions trace hq done⟩

end DesignThresholds.RankOne
