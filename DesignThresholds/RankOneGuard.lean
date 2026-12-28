module

public import DesignThresholds.RankOneArmMachine

@[expose] public section

/-! Scalar and physical bounds for the guarded rank-one run. The prospective
retirement test includes the next outcome before that bundle is read. -/
noncomputable section
namespace DesignThresholds.RankOne
open Finset Bulk.Partite Shared Switch
open scoped Classical
variable {q n B M initial : ℕ} {A : Type} [Fintype A] [DecidableEq A] [Zero A]

theorem Ledger.attempt_bound {X fixed : Finset (Face q n)} (a : Ledger q n B M initial X fixed)
    {θ φ τ : ℝ} (mp : 0<M) (budget : 2*B*q≤M) (cost : (initial:ℝ)≤θ*n)
    (fails : (a.failed.card:ℝ)≤φ*n) (rate : 2*θ+2*B*q*φ≤τ) : (a.tried.card:ℝ)≤τ*n := by
  have h := Nat.cast_le (α:=ℝ).mpr (a.attempts_bill budget mp)
  push_cast at h
  linarith only [h,mul_le_mul_of_nonneg_left fails (show (0:ℝ)≤2*B*q by positivity),
    cost,mul_le_mul_of_nonneg_right rate (Nat.cast_nonneg n)]

theorem Ledger.next_retired {X fixed : Finset (Face q n)} (a : Ledger q n B M initial X fixed)
    {φ τ χ : ℝ} (mp : 0<M) (bigF : 1≤φ*n) (bigT : 1≤τ*n)
    (fails : (a.failed.card:ℝ)≤φ*n) (tries : (a.tried.card:ℝ)≤τ*n)
    (bill : 2*q*φ+2*q*τ/M≤χ)
    (Q : Face q n) (pick : Q∈a.pending) (ok : Bool) :
    ((retirements q n M (insert Q a.tried) (if ok then a.failed else insert Q a.failed)).card:ℝ)≤χ*n := by
  let T := insert Q a.tried
  let F := if ok then a.failed else insert Q a.failed
  have tr : T⊆partite q n q := insert_subset (a.snap.snapshot.candidates (mem_sdiff.mp pick).1) a.rank
  have sub : F⊆T := by dsimp only [F];split <;> first | exact a.sub.trans (subset_insert ..) | exact insert_subset (mem_insert_self ..) (a.sub.trans (subset_insert ..))
  have count := Nat.cast_le (α:=ℝ).mpr (retirement_bill (M:=M) T F tr sub)
  push_cast at count
  have tc : (T.card:ℝ)≤a.tried.card+1 := by exact_mod_cast card_insert_le Q a.tried
  have fc : (F.card:ℝ)≤a.failed.card+1 := by
    dsimp only [F];split
    · linarith
    · exact_mod_cast card_insert_le Q a.failed
  have mpos : (0:ℝ)<M := Nat.cast_pos.mpr mp
  have paid : (2*q*φ)*M+2*q*τ≤χ*M := by
    have base := mul_le_mul_of_nonneg_right bill mpos.le
    rwa [add_mul,div_mul_cancel₀ _ mpos.ne'] at base
  change ((retirements q n M T F).card:ℝ)≤_
  apply le_of_mul_le_mul_right (a:= (M:ℝ)) _ mpos
  have fa := mul_le_mul_of_nonneg_left ((fc.trans (add_le_add fails bigF))) (Nat.cast_nonneg q (α:=ℝ))
  have ta := mul_le_mul_of_nonneg_left (tc.trans (add_le_add tries bigT)) (Nat.cast_nonneg q (α:=ℝ))
  linarith only [count,mul_le_mul_of_nonneg_right fa mpos.le,ta,mul_le_mul_of_nonneg_right paid (Nat.cast_nonneg n)]

theorem ArmState.safe_from_counts {X fixed : Finset (Face q n)} {e : ArmData q n A}
    (s : ArmState e B M initial X fixed) {τ σ K : ℝ} (hq : 0<q) (np : 0≤e.ν) (dp : 0≤e.D)
    (cc : 0≤e.C) (slots : (e.N:ℝ)≤n) (degreeCap : e.D≤K*(n:ℝ)^(q-1))
    (visits : (s.history.visits.length:ℝ)≤τ*n)
    (capU : e.ν+(freshFaces q 1 A).card*τ≤σ)
    (capL : (Fintype.card (Role e.sw):ℝ)*(e.ν+e.C*τ)*K≤σ) :
    s.safe σ := by
  have bounds := ServiceTrace.global s.history (k:=(freshFaces q 1 A).card) (fun _ _=>card_image_le) dp cc
  have start := mul_le_mul_of_nonneg_left slots np
  have visits' := mul_le_mul_of_nonneg_left visits cc
  refine ⟨?_,?_⟩
  · linarith only [bounds.1,start,mul_le_mul_of_nonneg_right capU (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_left visits (Nat.cast_nonneg (freshFaces q 1 A).card (α:=ℝ))]
  · have amount : e.ν*e.N+e.C*s.history.visits.length ≤ (e.ν+e.C*τ)*n := by linarith only [start,visits']
    have nn : 0≤(e.ν+e.C*τ)*n := (by positivity : 0≤ e.ν*e.N+e.C*s.history.visits.length).trans amount
    have both := mul_le_mul amount degreeCap dp nn
    calc
      _ ≤ _ := bounds.2
      _ ≤ (Fintype.card (Role e.sw):ℝ)*(((e.ν+e.C*τ)*n)*(K*(n:ℝ)^(q-1))) := mul_le_mul_of_nonneg_left both (Nat.cast_nonneg _)
      _ = ((Fintype.card (Role e.sw):ℝ)*(e.ν+e.C*τ)*K)*(n:ℝ)^q := by
        have pow : (n:ℝ)^q=(n:ℝ)^(q-1)*n := by
          rw [←pow_succ,show q-1+1=q by omega]
        rw [pow];ring
      _ ≤ _ := mul_le_mul_of_nonneg_right capL (by positivity)

end DesignThresholds.RankOne
