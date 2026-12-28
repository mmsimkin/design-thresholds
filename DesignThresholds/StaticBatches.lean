module

public import DesignThresholds.StaticCopyStep
public import DesignThresholds.PartiteAbsorberSite

@[expose] public section

/-! Shared calibration for finite sections of static placement. Every source
estimate is charged at its own dimension, including the empty test. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset Replacement PartiteLift PartiteAbsorber Template.Copies RefinedAbsorption
open scoped Classical
variable {q n h : ℕ} {S : Type} [Fintype S]

theorem source_room {r Q labels width n₀ : ℕ} {M a ε δ₀ ε₀ : ℝ} {B : ℕ→ℝ}
    (cal : PlacementCalibration r Q labels width M a B δ₀ ε₀ n₀)
    (hn : n₀≤n) (ep : 0≤ε) (scale : 1≤ε*n)
    (j : ℕ) (small : j<r) (l : ℕ) (charge : (l:ℝ)*width≤M*ε*(n:ℝ)^(r-j)) :
    ((l:ℝ)+1)*width≤ B j*ε*(n:ℝ)^(r-j)/2 := by
  have np : 1≤(n:ℝ) := by exact_mod_cast (cal.large n hn).1
  let v := ε*(n:ℝ)^(r-j)
  have grow : (n:ℝ)≤(n:ℝ)^(r-j) := by simpa using pow_le_pow_right₀ np (show 1≤r-j by omega)
  have one : 1≤v := scale.trans (mul_le_mul_of_nonneg_left grow ep)
  have margin := mul_le_mul_of_nonneg_right (cal.covers j) (show 0≤v by linarith)
  have extra := le_mul_of_one_le_right (Nat.cast_nonneg width (α:=ℝ)) one
  change _≤B j*ε*(n:ℝ)^(r-j)/2
  rw [mul_assoc] at charge ⊢
  change (l:ℝ)*width≤M*v at charge
  change ((l:ℝ)+1)*width≤B j*v/2
  linarith only [charge,extra,margin]

omit [Fintype S] in
theorem static_copy_batch (sites : Finset S) (root : S→Physical q n) (rank : ∀ s∈sites,root s∈partite q n (h+1))
    (pos : S→Bool) (forbidden : Finset (Physical q n)) {n₀ : ℕ} {B : ℕ→ℝ} {M a ε δ₀ ε₀ : ℝ}
    (cal : PlacementCalibration (h+1) (copyWidth q (h+1)*2^(h+1)) (2*(h+1)+q*(2^q+1)) (copyWidth q (h+1)) M a B δ₀ ε₀ n₀)
    (rq : h+1<q) (hn : n₀≤n) (ep : 0<ε) (small : ε≤ε₀) (ap : 0≤a) (scale : 1≤ε*n)
    (ban : ∀ C∈partite q n h,(degree forbidden C:ℝ)≤a*ε*n)
    (source : ∀ C : Physical q n,C.card≤h →
      ((sites.filter (fun s => C⊆root s)).card:ℝ)*copyWidth q (h+1)≤M*ε*(n:ℝ)^(h+1-C.card)) :
    ∃ J : S→Finset (Physical q n),
      (∀ s∈sites, J s⊆partite q n (h+1) ∧ (J s).card≤copyWidth q (h+1) ∧ Disjoint (J s) forbidden ∧
        (fun e => indicator (J s) e-signUnit (pos s)*indicator {root s} e)∈balancedGroup q (h+1) n) ∧
      (sites : Set S).PairwiseDisjoint J ∧ ∀ C : Physical q n,C.card≤h →
        (degree (sites.biUnion J) C:ℝ)≤B C.card*ε*(n:ℝ)^(h+1-C.card) := by
  let ok (s : S) (J : Finset (Physical q n)) := J⊆partite q n (h+1) ∧ J.card≤copyWidth q (h+1) ∧ Disjoint J forbidden ∧
    (fun e => indicator J e-signUnit (pos s)*indicator {root s} e)∈balancedGroup q (h+1) n
  obtain ⟨J,worked,apart,_,load⟩ := sparse_placements sites (copyWidth q (h+1)) {C | C.card≤h}
    (fun C => B C.card*ε*(n:ℝ)^(h+1-C.card)) (fun s C => C⊆root s) ok (·∈partite q n (h+1))
    (fun C sc => source_room cal hn ep.le scale C.card (Nat.lt_succ_of_le sc) _ (by
      convert source C sc using 1
      congr 3;ext s;simp)) (by
      intro s hs W good load
      obtain ⟨D,legal,width,bal,away,sep,peak⟩ := static_copy (root s) (rank s hs) (pos s) W forbidden cal rq hn ep small ap ban good load
      exact ⟨D,⟨legal,width,away,bal⟩,legal,width,sep,fun e he C hc sub miss => peak e he C sub hc miss⟩)
  exact ⟨J,worked,apart,load⟩

end DesignThresholds.PartiteList
