module

public import DesignThresholds.PartiteBulkDraw
public import DesignThresholds.PartiteBulkPhysical
public import DesignThresholds.PartiteBulkRates

@[expose] public section

/-! The partite case of the logarithmic bulk packing lemma in §2. -/
noncomputable section
open Classical Filter Finset
namespace DesignThresholds.Bulk.Partite
open Ordinary (choose_rates auxiliaryRate pivotRate ordinaryScale)

/-- A uniform finite error for the two physical samples of the partite
logarithmic bulk lemma. The constants δ₀,C precede β, the cutoff in n
precedes the entire host, and every admissible transversal completion is counted once. -/
theorem logarithmic_rate {q r lam : ℕ} (hr : 0<r) (rq : r<q) (lp : 0<lam)
    {a ψ : ℝ} (ap : 0<a) (ψp : 0<ψ) :
    ∃ δ₀ C : ℝ,0<δ₀ ∧ 0<C ∧ ∀ β B : ℝ,0<β → 0≤B → ∀ᶠ n : ℕ in atTop,
    ∀ δ : ℝ,0≤δ → δ≤δ₀ → ∀ (O : Set (Face q n)) (m : Face q n → ℕ) (Y Z : Finset (Face q n)),
    Robust.Instance (partite q n) (Robust.partClasses q n) q r lam n δ O m Z →
    Robust.Balanced q r n m → Y⊆partite q n r → (∀ f∈Y,0 < m f) → (∀ I∈partite q n (r-1),(degree Y I:ℝ) ≤ δ*n) →
    (∀ e∈partite q n (r-1),∀ I∈ordinary q r,∀ J∈ordinary q r,e.image Prod.fst⊆I → e.image Prod.fst⊆J →
      |ReserveThinning.faceProjection I e Y-ReserveThinning.faceProjection J e Y|≤B*Real.sqrt (n*Real.log n)) →
    (∀ f∈faces r m Y,β*(n:ℝ)^(q-r) ≤ (ReserveThinning.central (host q Z) Y r f).card) →
    failure (q := q) r m Y Z (rate (q-r) n 1 (r+a+ψ)) (auxiliaryRate (q-r) n C) ≤
      (3*q.choose r+(q.choose r)^2:ℕ)*(n:ℝ)^(-(a+min 1 (ψ/2/2))) := by
  let s := q-r
  let d := q.choose r
  have sp : 0<s := Nat.sub_pos_of_lt rq
  have dp : 0<d := Nat.choose_pos rq.le
  let Cw := (lam:ℝ)+1
  have wp : 0<Cw := by dsimp [Cw];positivity
  obtain ⟨δ₁,δp,Nw,weights⟩ := partite_weights q r lam
  obtain ⟨ε,A,ep,An,rates⟩ := choose_rates (s := s) (r := r) sp dp lp ap.le ψp wp
  obtain ⟨δ₂,δp₂,Ne,extension⟩ := uniform_strong_blocks q r ep
  obtain ⟨Nd,ξ,ξp,ξs,nib⟩ := nibble hr rq
  let b := 3*r+⌈a⌉₊+5
  have bs : 2*(r:ℝ)+a+1 < b := by
    dsimp [b]; push_cast; linarith only [Nat.le_ceil a,Nat.cast_nonneg r (α := ℝ)]
  refine ⟨min δ₁ δ₂,Cw+1,lt_min δp δp₂,by positivity,?_⟩
  intro β B bp Bn
  let ρ := β/(2*lam*d)
  have ρp : 0 < ρ := by dsimp [ρ]; positivity
  have ready := Draw.uniform_readiness_window d lam r b d dp lp ap.le (half_pos ψp) ξp ξs.le ρp An bs
  filter_upwards [ready,rates ξ ξp,tendsto_bulkScale.eventually_ge_atTop (Nd:ℝ),
    eventually_ge_atTop Nw,eventually_ge_atTop Ne,eventually_ge_atTop (1:ℕ),
    row_error_small (4*(3:ℝ)^d*r*B+1) (by positivity)] with n ready hRate big nw ne n1 smallRow
  intro δ hδ small O m Y Z data balanced yr yp sparse disc reserve
  obtain ⟨w,wb,supp,rows⟩ := weights n nw δ B hδ (small.trans (min_le_left ..)) Bn O m Y Z data balanced yr yp sparse disc
  have off (t : Face q n) (bad : t∉blocks r m Y Z) : w t=0 := by
    by_contra ne
    obtain ⟨allowed,pos⟩ := supp t ne
    exact bad (mem_filter.mpr ⟨allowed,fun f hf => mem_filter.mpr ⟨subface (mem_sdiff.mp allowed).1 hf,pos f hf⟩⟩)
  let D := (bulkScale n:ℝ)
  let p := rate s n 1 (r+a+ψ)
  let pAux := auxiliaryRate s n (Cw+1)
  let P := pivotRate s n lam d ξ
  let scale := ordinaryScale D
  have rateLe := partite_rate_le s n (R := r+a+ψ) (by positivity) n1
  have pMain : 0≤p ∧ p≤1 := ⟨by dsimp [p,rate];positivity [Real.log_nonneg (show (1:ℝ)≤n by exact_mod_cast n1)],
    rateLe.trans hRate.main.2⟩
  obtain ⟨W,stats⟩ := draw m Y Z data.bounded w (fun t => (wb t).1) off rows pMain hRate.aux
    hRate.ordinary hRate.pivot (fun i => (add_le_add (mul_le_mul_of_nonneg_left (wb i.val).2 hRate.ordinary) le_rfl).trans hRate.budget)
  have Upos := projected_positive m Y (r := r)
  have roots : (U r m Y).image Prod.fst⊆partite q n r := Upos ▸ filter_subset ..
  have width (i : host q Z) : (bd r i).card=d := by rw [bd,card_powersetCard,(mem_partite.mp (mem_sdiff.mp i.property).1).1]
  have incl (i : host q Z) : bd r i⊆partite q n r := fun _ h => subface (mem_sdiff.mp i.property).1 h
  have base (i : host q Z) : W.main i+W.aux i ≤ p+pAux := by
    rw [stats.main,stats.auxiliary]
    split_ifs <;> first | exact le_rfl | linarith only [pMain.1]
  have st (f) : ∑ i∈Product.star (bd r) f,∑ o∈Draw.unionTest,W.law.p i o ≤ A*Real.log n := by
    apply (Draw.physical_star_mean W (bd r) f base).trans
    exact (mul_le_mul_of_nonneg_right (show ((Product.star (bd (q:=q) (Z:=Z) r) f).card:ℝ) ≤ (n:ℝ)^s by exact_mod_cast star_bound (r:=r) Z f) (add_nonneg pMain.1 hRate.aux.1)).trans ((mul_le_mul_of_nonneg_left (add_le_add rateLe (le_refl pAux)) (pow_nonneg (Nat.cast_nonneg n) s)).trans hRate.star)
  have av (f) (hf : f∈(U r m Y).image Prod.fst) :
      (r+a+ψ/2)*Real.log n ≤ Product.countMean W.law (fun i => Draw.availableTest (eligible r m Y Z i ∧ f∈bd r i)) := by
    rw [stats.available]
    have live := Upos ▸ hf
    obtain ⟨fr,fp⟩ := mem_filter.mp live
    have good := (data.supported f (fun z => by simp [Fractional.residual,z] at fp)).2
    have dens := extension n ne δ hδ (small.trans (min_le_right ..)) lam O m Y Z data yr sparse f fr good
    exact (hRate.available.trans_eq (partite_available s n r ε a ψ (Cw+1))).trans (mul_le_mul_of_nonneg_right (dens.trans
      (Nat.cast_le.mpr (availability_count lp O m Y Z live))) (mul_nonneg pMain.1 (sub_nonneg.mpr hRate.aux.2)))
  have cd (p' : Face q n × Face q n) (hp : p'∈Draw.pairs (partite q n r)) :
      Product.countMean W.law (fun i => if p'.1∈bd r i ∧ p'.2∈bd r i then Draw.unionTest else ∅) ≤ A*Real.log n/n := by
    apply (Draw.physical_pair_mean W (bd r) p'.1 p'.2 base).trans
    exact (mul_le_mul_of_nonneg_right (show ((univ.filter (fun i : host q Z => p'.1∈bd r i ∧ p'.2∈bd r i)).card:ℝ) ≤ (n:ℝ)^(s-1) by exact_mod_cast pair_bound Z hp) (add_nonneg pMain.1 hRate.aux.1)).trans ((mul_le_mul_of_nonneg_left (add_le_add rateLe (le_refl pAux)) (pow_nonneg (Nat.cast_nonneg n) (s-1))).trans hRate.pair)
  have rm (c) (hc : c∈U r m Y) : ρ*D^(1-ξ/2) ≤ Product.degreeMean W.law (fun _ o => Draw.resLabels (designated m) o) c ∧
      Product.degreeMean W.law (fun _ o => Draw.resLabels (designated m) o) c ≤ 2*D := by
    rw [stats.pivot c hc]
    have live : c.1∈faces r m Y := Upos ▸ mem_image_of_mem Prod.fst hc
    have upper : (ReserveThinning.central (host q Z) Y r c.1).card ≤ n^s := by
      rw [← reserve_count]
      exact (card_le_card (filter_subset_filter _ (Subset.rfl (s := univ)))).trans (by
        apply le_trans _ (star_bound Z c.1)
        exact card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩))
    refine ⟨?_,(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr upper) hRate.pivot).trans ?_⟩
    · rw [← hRate.reserve_lower β]
      exact mul_le_mul_of_nonneg_right (reserve c.1 live) hRate.pivot
    · simpa only [Nat.cast_pow] using hRate.reserve_upper
  have rr := ready (bd (q := q) (Z := Z) r) (U r m Y) Prod.fst Y (partite q n r) incl roots yr
    (by rw [card_partite]) W (designated m) pick (fun _ => rfl) (fun _ => rfl)
    (copies_disjoint ..) (eligible r m Y Z) (pick_allowed m Y Z) width (multiplicity m Y data.bounded) st av cd
    (fun c _ => (stats.side c).trans hRate.side) (fun c hc => (stats.ordinary c hc).trans smallRow) rm
  apply (physical_transfer m Y Z W _ stats.main stats.auxiliary
    (fun x h => nib D big m Y Z yp W x _ b (ballSize n) lam h)).trans rr

/-- Little-o form, uniform over the complete input to the bulk packing after
the fixed reserve density β and requested probability tolerance. -/
theorem logarithmic_bulk {q r lam : ℕ} (hr : 0<r) (rq : r<q) (lp : 0<lam)
    {a ψ : ℝ} (ap : 0<a) (ψp : 0<ψ) :
    ∃ δ₀ C : ℝ,0<δ₀ ∧ 0<C ∧ ∀ β B : ℝ,0<β → 0≤B → ∀ η : ℝ,0<η → ∃ N : ℕ, ∀ n≥N,
    ∀ δ : ℝ,0≤δ → δ≤δ₀ → ∀ (O : Set (Face q n)) (m : Face q n → ℕ) (Y Z : Finset (Face q n)),
    Robust.Instance (partite q n) (Robust.partClasses q n) q r lam n δ O m Z →
    Robust.Balanced q r n m → Y⊆partite q n r → (∀ f∈Y,0 < m f) → (∀ I∈partite q n (r-1),(degree Y I:ℝ) ≤ δ*n) →
    (∀ e∈partite q n (r-1),∀ I∈ordinary q r,∀ J∈ordinary q r,e.image Prod.fst⊆I → e.image Prod.fst⊆J →
      |ReserveThinning.faceProjection I e Y-ReserveThinning.faceProjection J e Y|≤B*Real.sqrt (n*Real.log n)) →
    (∀ f∈faces r m Y,β*(n:ℝ)^(q-r) ≤ (ReserveThinning.central (host q Z) Y r f).card) →
    failure (q := q) r m Y Z (rate (q-r) n 1 (r+a+ψ)) (auxiliaryRate (q-r) n C) ≤ η*(n:ℝ)^(-a) := by
  obtain ⟨δ₀,C,dp,cp,run⟩ := logarithmic_rate (lam := lam) hr rq lp ap ψp
  refine ⟨δ₀,C,dp,cp,?_⟩
  intro β B bp Bn η ηp
  let γ := min 1 (ψ/2/2)
  have gp : 0<γ := lt_min zero_lt_one (by positivity)
  have grow := (tendsto_rpow_atTop gp).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  apply eventually_atTop.mp
  filter_upwards [run β B bp Bn,grow.eventually_ge_atTop ((3*q.choose r+(q.choose r)^2:ℕ)/η),eventually_ge_atTop (1:ℕ)] with n h enough hn
  intro δ hδ small O m Y Z data balanced yr yp sparse disc reserve
  apply (h δ hδ small O m Y Z data balanced yr yp sparse disc reserve).trans
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have rate : (3*q.choose r+(q.choose r)^2:ℕ) ≤ (n:ℝ)^γ*η := (div_le_iff₀ ηp).mp enough
  rw [show -(a+min 1 (ψ/2/2))= -γ+-a by dsimp [γ]; ring,Real.rpow_add np,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg np.le _)
  rw [Real.rpow_neg np.le,← div_eq_mul_inv,div_le_iff₀ (Real.rpow_pos_of_pos np _)]
  linarith only [rate]

end DesignThresholds.Bulk.Partite
