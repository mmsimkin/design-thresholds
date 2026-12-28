module

public import DesignThresholds.PartitePieceSystem
public import DesignThresholds.PartiteAbsorberRefill
public import DesignThresholds.TemplateTransport

@[expose] public section

/-! A single plan for all partite template repairs. Copy ceilings are chosen
before absorber ceilings, and the added burden of live absorber faces
changes only the allowed sparsity in subsequent copy placements. -/
noncomputable section
namespace DesignThresholds.PartiteLift
open Finset Replacement Template.Copies Template.Signed
open scoped Classical

structure PlacementPlan (q h mult : ℕ) where
  M : ℕ
  K : ℝ
  positive : 0<K
  lowerδ : ℝ
  lowerN : ℕ
  lower : LowerService q (h+1) h M K lowerδ lowerN
  copyL : ℕ→ℝ
  A : ℝ
  bounds : ∀j≤h,(q:ℝ)^h+copyL j≤A
  a0 : 0≤A
  b : ℕ
  labels : ℕ
  absL : ℕ→ℝ
  copyδ : ℝ
  copyε : ℝ
  copyN : ℕ
  absδ : ℝ
  absε : ℝ
  absN : ℕ
  δ : ℝ
  ε : ℝ
  N : ℕ
  δpos : 0<δ
  εpos : 0<ε
  lowerSmall : δ≤lowerδ
  copySmall : δ≤copyδ ∧ ε≤copyε
  absSmall : δ≤absδ ∧ ε≤absε
  large : lowerN≤N ∧ copyN≤N ∧ absN≤N
  copies : PlacementCalibration (h+1) (topTests q h M) (topLabels q h M) (topWidth q h M) (K*1*topWidth q h M)
    (1+absL h) copyL copyδ copyε copyN
  absorbers : AbsCalibration q h (q.choose (h+1)*max 1 (topWidth q h M)) b labels (A*mult) A absL absδ absε absN

theorem placement_plan (q h mult : ℕ) (rq : h+1<q) : Nonempty (PlacementPlan q h mult) := by
  obtain ⟨M,_,K,kp,δL,lp,nL,⟨service⟩⟩ := lower_service q (h+1) h (by omega) rq
  obtain ⟨B,δC,cp,εC,_,nC,copy⟩ := copy_constants q h M K 1 0 kp.le zero_le_one le_rfl
  let A := (q:ℝ)^h+∑j∈range (h+1),B j
  have lowerBound (j) (sj:j≤h) : (q:ℝ)^h+B j≤A :=
    add_le_add_right (single_le_sum (fun i _=>(copy.positive i).le) (mem_range.mpr (by omega : j<h+1))) _
  have a0 : 0≤A := (add_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (copy.positive 0).le).trans (lowerBound 0 (Nat.zero_le _))
  obtain ⟨b,labels,D,δA,ap,εA,sp,nA,abs⟩ := absorber_constants q h (q.choose (h+1)*max 1 (topWidth q h M)) rq (A*mult) A (mul_nonneg a0 (Nat.cast_nonneg _)) a0
  obtain ⟨ε,ep,cal⟩ := copy.extra_forbidden (1+D h) (by have := (abs.placement.positive h).le;linarith)
  exact ⟨⟨M,K,kp,δL,nL,service,B,A,lowerBound,a0,b,labels,D,δC,ε,nC,δA,εA,nA,
    min δL (min δC δA),min ε εA,max nL (max nC nA),lt_min lp (lt_min cp ap),lt_min ep sp,min_le_left ..,
    ⟨(min_le_right ..).trans (min_le_left ..),min_le_left ..⟩,⟨(min_le_right ..).trans (min_le_right ..),min_le_right ..⟩,
    ⟨le_max_left ..,(le_max_left ..).trans (le_max_right ..),(le_max_right ..).trans (le_max_right ..)⟩,cal,abs⟩⟩

variable {q h n : ℕ}

structure StaticGeometry (q h n mult : ℕ) (original Y blocks : Finset (Physical q n)) (ε : ℝ) : Prop where
  originalRank : original⊆partite q n (h+1)
  extraRank : Y⊆partite q n (h+1)
  blocksRank : blocks⊆partite q n q
  disjoint : Disjoint original Y
  boundaries : ∀Q∈blocks,Q.powersetCard (h+1)⊆original∪Y
  ridgeX : ∀T∈partite q n h,(degree original T:ℝ)≤ε*n
  ridgeY : ∀T∈partite q n h,(degree Y T:ℝ)≤ε*n
  ridgeBlocks : ∀T∈partite q n h,(degree blocks T:ℝ)≤ε*n
  sharing : ∀f∈partite q n (h+1),degree blocks f ≤ mult

theorem face_ridge {r : ℕ} {F : Finset (Physical q n)} (rank : F⊆partite q n r) {j : ℕ} {C : ℝ} (pos : 0≤C)
    (ridge : ∀T∈partite q n j,(degree F T:ℝ)≤C) (T : Physical q n) (size : T.card=j) : (degree F T:ℝ)≤C := by
  by_cases found : (star F T).Nonempty
  · obtain ⟨S,mem⟩ := found
    obtain ⟨hs,sub⟩ := mem_filter.mp mem
    exact ridge T (size ▸ Bulk.Partite.downward (rank hs) sub)
  · simpa only [degree,show F.filter (T⊆·)=∅ from not_nonempty_iff_eq_empty.mp found,card_empty,Nat.cast_zero] using pos

theorem ridge_down {r : ℕ} {F : Finset (Physical q n)} (rank : F⊆partite q n r) (large : h≤r) {ε : ℝ} (ep : 0≤ε)
    (ridge : ∀T∈partite q n h,(degree F T:ℝ)≤ε*n) (qp : 0<q) (C : Physical q n) (small : C.card≤h) :
    (degree F C:ℝ)≤(q:ℝ)^h*ε*(n:ℝ)^(h+1-C.card) := by
  have hit := Template.occurrences_through F id C small (fun t ht=>large.trans_eq (mem_partite.mp (rank ht)).1.symm)
    (fun T sz _=>face_ridge rank (mul_nonneg ep (Nat.cast_nonneg _)) ridge T sz)
  simp only [id_eq,Fintype.card_prod,Fintype.card_fin] at hit
  have comb := (Nat.choose_le_pow (q*n-C.card) (h-C.card)).trans (Nat.pow_le_pow_left (Nat.sub_le ..) _)
  have bound : (((q*n-C.card).choose (h-C.card):ℕ):ℝ)≤((q:ℝ)*n)^(h-C.card) := by exact_mod_cast comb
  rw [mul_pow] at bound
  apply hit.trans ((mul_le_mul_of_nonneg_right bound (mul_nonneg ep (Nat.cast_nonneg n))).trans _)
  rw [show h+1-C.card=(h-C.card)+1 by omega,pow_succ]
  have increase := pow_le_pow_right₀ (a:=(q:ℝ)) (by exact_mod_cast qp) (Nat.sub_le h C.card)
  have nonneg := mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) (h-C.card)) ep) (Nat.cast_nonneg n)
  nlinarith only [mul_le_mul_of_nonneg_right increase nonneg]

end DesignThresholds.PartiteLift
