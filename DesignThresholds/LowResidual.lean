module

public import DesignThresholds.LowRepair

@[expose] public section

/-! The residual robust input after greedy coverage on the exposed
stars. Every used block still represents one physical choice. -/
noncomputable section
namespace DesignThresholds.Process.LowRepair
open Finset Robust Filter
open scoped Classical Topology
variable {V : Type} [DecidableEq V] {Q F L : Finset (Finset V)} {q r n lam : ℕ}

theorem defect_bound (R : LowRepair Q F L lam) (rank : ∀e∈F,e.card=r)
    (blocks : ∀B∈Q,B.card=q) (O : Set (Finset V)) :
    (defects O F R.residual lam).card ≤ L.card*lam*(q.choose r) := by
  have small : defects O F R.residual lam⊆R.blocks.biUnion (fun B=>B.powersetCard r) := by
    intro e he
    obtain ⟨present,_,damaged⟩ := mem_filter.mp he
    have used : (R.blocks.filter (e⊆·)).Nonempty := by
      by_contra missing
      have zero := not_nonempty_iff_eq_empty.mp missing
      exact damaged (by simp [residual,fullDemand,present,degree,zero])
    obtain ⟨B,hB⟩ := used
    obtain ⟨hit,sub⟩ := mem_filter.mp hB
    exact mem_biUnion.mpr ⟨B,hit,mem_powersetCard.mpr ⟨sub,rank e present⟩⟩
  exact (card_le_card small).trans ((card_biUnion_le_card_mul _ _ (q.choose r)
    (fun B hb=>by simp [card_powersetCard,blocks B (R.host hb)])).trans (Nat.mul_le_mul_right _ R.small))

theorem full_instance {ambient : ℕ→Finset (Finset V)} {classes : Finset (Finset V)} {ζ : ℝ}
    (R : LowRepair (ambient q) (ambient r) L lam)
    (base : Instance ambient classes q r lam n ζ (complete ambient r) (fullDemand (ambient r) lam) ∅)
    (shape : ∀j,∀e∈ambient j,e.card=j) (small : ((L.card*lam*(q.choose r):ℕ):ℝ)≤ζ*n) :
    Instance ambient classes q r lam n ζ (complete ambient r) R.residual ∅ where
  empty_good := base.empty_good
  legal := base.legal
  downward := base.downward
  extensions := base.extensions
  bounded e := (Nat.sub_le ..).trans (base.bounded e)
  supported e ne := base.supported e (fun zero=>ne (by simp [residual,zero]))
  sparse I _ := (Nat.cast_le.mpr ((card_filter_le ..).trans (R.defect_bound (shape r) (shape q) _))).trans small
  forbidden := base.forbidden
  forbidden_degree := base.forbidden_degree

theorem ordinary_input {L : Finset (Finset (Fin n))} (R : LowRepair (ordinary n q) (ordinary n r) L lam)
    (hr : 1≤r) (lp : 1≤lam) (adm : Admissible q r lam n) {ζ : ℝ} (zn : 0≤ζ)
    (small : ((L.card*lam*(q.choose r):ℕ):ℝ)≤ζ*n) :
    Instance (ordinary n) {univ} q r lam n ζ (complete (ordinary n) r) R.residual ∅ ∧
      OrdinaryDivisible q r n R.residual :=
  ⟨R.full_instance (complete_instance _ _ zn hr (by simp) (fun _ _ h=>mem_ordinary.mp h) (by simp))
      (fun _ _ h=>mem_ordinary.mp h) small,
    ordinaryDivisible_sub_degree (ordinary_full_divisible adm) R.host (R.fits lp)⟩

theorem partite_input {L : Finset (Finset (Fin q×Fin n))} (R : LowRepair (partite q n q) (partite q n r) L lam)
    (hr : 1≤r) (lp : 1≤lam) {ζ : ℝ} (zn : 0≤ζ)
    (small : ((L.card*lam*(q.choose r):ℕ):ℝ)≤ζ*n) :
    Instance (partite q n) (partClasses q n) q r lam n ζ (complete (partite q n) r) R.residual ∅ ∧
      Balanced q r n R.residual :=
  ⟨R.full_instance (complete_instance _ _ zn hr (by simp) (fun _ _ h=>(mem_partite.mp h).1) partite_down)
      (fun _ _ h=>(mem_partite.mp h).1) small,
    balanced_sub_degree (partite_full_balanced q r n lam) R.host (R.fits lp)⟩

theorem sparse_eventually (q r lam : ℕ) {ζ : ℝ} (zp : 0<ζ) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,(k:ℝ)≤(n:ℝ)^(1/4:ℝ) → ((k*lam*(q.choose r):ℕ):ℝ)≤ζ*n := by
  have grow := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/4)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [grow.eventually_ge_atTop ((lam:ℝ)*(q.choose r)/ζ),eventually_ge_atTop (1:ℕ)] with n en hn
  intro k kl
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have fit := (div_le_iff₀ zp).mp en
  change (lam:ℝ)*(q.choose r)≤(n:ℝ)^(3/4:ℝ)*ζ at fit
  have split : (n:ℝ)^(1/4:ℝ)*n^(3/4:ℝ)=n := by rw [←Real.rpow_add np,show (1/4:ℝ)+3/4=1 by norm_num,Real.rpow_one]
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left fit (Real.rpow_nonneg np.le (1/4)),congrArg (fun a : ℝ=>a*ζ) split,
    mul_le_mul_of_nonneg_right kl (show 0≤(lam:ℝ)*(q.choose r:ℝ) by positivity)]

/-- Blocks sampled fictitiously on H cannot occur in the residual
decomposition because each contains a zero-demand low face. -/
theorem finish (R : LowRepair Q F L lam) (lp : 1≤lam) (available prefixBlocks : Finset (Finset V))
    (early : R.blocks⊆prefixBlocks) (outside : ∀B∈available,B∉prefixBlocks → ∃e∈L,e⊆B)
    (sol : Decomposes F ∅ R.residual available) : Solvable F lam prefixBlocks := by
  obtain ⟨Y,allowed,exactDeg⟩ := sol
  have away (B) (hb : B∈Y) (e) (he : e∈L) : ¬e⊆B := by
    intro sub
    have non : 0<degree Y e := card_pos.mpr ⟨B,mem_filter.mpr ⟨hb,sub⟩⟩
    rw [exactDeg e (R.low he),R.zero he] at non
    omega
  have inside : Y⊆prefixBlocks := by
    intro B hb
    by_contra out
    obtain ⟨e,he,sub⟩ := outside B ((allowed.trans sdiff_subset) hb) out
    exact away B hb e he sub
  have split : Disjoint R.blocks Y := disjoint_left.mpr fun B h hY=>by
    obtain ⟨e,he,sub⟩ := R.touches B h
    exact away B hY e he sub
  refine ⟨R.blocks∪Y,union_subset early inside,?_⟩
  intro e he
  have sum : degree (R.blocks∪Y) e=degree R.blocks e+degree Y e := by
    simp only [degree,filter_union];exact card_union_of_disjoint (split.mono (filter_subset ..) (filter_subset ..))
  rw [sum,exactDeg e he,residual,Nat.add_sub_of_le (R.fits lp e he),fullDemand,ite_eq_left he]

end DesignThresholds.Process.LowRepair
