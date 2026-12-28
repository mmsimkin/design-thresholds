module

public import DesignThresholds.PartiteBulkHost

@[expose] public section

/-! The law and first moments of the §2 partite construction, using
physical permitted q-blocks as coordinates and the actual labelled alternatives. -/
noncomputable section
open Classical Finset
namespace DesignThresholds.Bulk.Partite

structure MomentData {n q r : ℕ} (m : Face q n → ℕ) (Y Z : Finset (Face q n))
    (W : ActionWeights (Alt (q := q) r m Y Z)) (lam : ℕ) (p pAux scale P err : ℝ) : Prop where
  main : ∀ i,W.main i=if eligible r m Y Z i then p else 0
  auxiliary : ∀ i,W.aux i=pAux
  available : ∀ f : Face q n, Product.countMean W.law (fun i => Draw.availableTest (eligible r m Y Z i ∧ f∈bd r i)) =
    (univ.filter (fun i : host q Z => eligible r m Y Z i ∧ f∈bd r i)).card*(p*(1-pAux))
  ordinary : ∀ c ∈ U r m Y,|Product.degreeMean W.law (fun _ o => Draw.ordLabels (designated m) o) c - scale| ≤ scale*err
  pivot : ∀ c ∈ U r m Y,Product.degreeMean W.law (fun _ o => Draw.resLabels (designated m) o) c =
    (ReserveThinning.central (host q Z) Y r c.1).card*P
  side : ∀ c,Product.countMean W.law (Draw.test (fun i => Draw.resSides (bd r i) (Draw.fiber (U r m Y) Prod.fst) Prod.fst Y (designated m) c)) ≤
    (n:ℝ)^(q-r)*((q.choose r*lam:ℕ)*P)

/-- Categorical draw with the given main rate, auxiliary rate and fractional
weights. Its marginal equalities count each physical block only once. -/
theorem draw {n q r lam : ℕ} (m : Face q n → ℕ) (Y Z : Finset (Face q n))
    (cap : ∀ f,m f ≤ lam) (w : Face q n → ℝ) (wn : ∀ t,0≤w t)
    (off : ∀ t,t ∉ blocks r m Y Z → w t=0)
    {err : ℝ} (rows : ∀ f∈partite q n r, |(Fractional.residual m Y f:ℝ) - ∑ t∈star (partite q n q) f,w t| ≤ err)
    {p pAux scale P : ℝ} (hp : 0≤p ∧ p≤1) (ha : 0≤pAux ∧ pAux≤1) (hs : 0 ≤ scale) (pp : 0≤P)
    (budget : ∀ i : host q Z, scale*w i.val+(q.choose r*lam:ℕ)*P ≤ pAux) :
    ∃ W : ActionWeights (Alt (q := q) r m Y Z), MomentData m Y Z W lam p pAux scale P err := by
  classical
  let cp := Draw.fiber (U r m Y) Prod.fst
  let pMain (i : host q Z) := if eligible r m Y Z i then p else 0
  have pm (i) : 0 ≤ pMain i ∧ pMain i ≤ 1 := by dsimp [pMain]; split_ifs <;> first | exact hp | norm_num
  have sz (i : host q Z) : (bd r i).card=q.choose r := by
    rw [bd,card_powersetCard,(mem_partite.mp (mem_sdiff.mp i.property).1).1]
  let W := Draw.weights (bd (q := q) (Z := Z) r) cp Prod.fst Y pMain (fun _ => pAux) (fun i => scale*w i.val)
    (fun _ => P) pm (fun _ => ha) (fun i => mul_nonneg hs (wn i.val)) (fun _ => pp) lam
    (multiplicity m Y cap) (fun i => by rw [sz i]; exact budget i)
  have spec (i : host q Z) (a : Alt r m Y Z i) : W.action i a = Draw.mass (scale*w i.val) P a := rfl
  have pr (f : Face q n) (c : Copy q n) (h : c∈cp f) : c.1=f := (mem_filter.mp h).2
  have metrics (c : Copy q n) (cu : c∈U r m Y) : c.1∈faces r m Y := by
    rw [← projected_positive]; exact mem_image_of_mem Prod.fst cu
  have supp (i : host q Z) (nz : scale*w i.val≠0) (f) (hf : f∈bd r i) : (cp f).Nonempty := by
    have wi : i.val∈blocks r m Y Z := by
      by_contra bad; exact nz (by simp [off _ bad])
    have live := (mem_filter.mp wi).2 hf
    have cnt := live_fiber m Y (mem_filter.mp live).1
    exact card_pos.mp ((mem_filter.mp live).2.trans_eq cnt.symm)
  have disj : Disjoint (U r m Y) (Y.image (designated m)) := copies_disjoint .. 
  refine ⟨W,fun _ => rfl,fun _ => rfl,?_,?_,?_,?_⟩
  · intro f
    unfold Draw.availableTest
    rw [W.available_mean]
    calc _ = ∑ i ∈ univ.filter (fun i : host q Z => eligible r m Y Z i ∧ f∈bd r i), p*(1-pAux) := by
           rw [sum_filter]
           apply sum_congr rfl
           intro i _
           by_cases h : eligible r m Y Z i <;> simp [h,W,Draw.weights,pMain]
         _ = _ := by simp
  · intro c cu
    have live := metrics c cu
    obtain ⟨fr,pos⟩ := mem_filter.mp live
    rw [Draw.degreeMean_eq_countMean]
    simp_rw [Draw.ordinary_label_test]
    rw [Draw.ordinary_mean _ cp Prod.fst Y pr (mem_filter.mpr ⟨cu,rfl⟩) W scale (fun i => w i.val) (fun _ => P) spec supp,
      weight_sum m Y Z w off fr,show (cp c.1).card=Fractional.residual m Y c.1 from live_fiber m Y fr]
    let z := (Fractional.residual m Y c.1:ℝ)
    have one : 1≤z := by dsimp only [z]; exact_mod_cast (show 1≤Fractional.residual m Y c.1 from pos)
    let a := ∑ t∈star (partite q n q) c.1,w t
    have eq : scale*a/z-scale = scale*(a-z)/z := by
      field_simp [show z≠0 by linarith only [one]]
    change |scale*a/z-scale| ≤ _
    rw [eq,abs_div,abs_mul,abs_of_nonneg hs,abs_of_nonneg (zero_le_one.trans one)]
    apply (div_le_self (mul_nonneg hs (abs_nonneg _)) one).trans
    exact mul_le_mul_of_nonneg_left ((abs_sub_comm a z).le.trans (rows _ fr)) hs
  · intro c cu
    rw [Draw.degreeMean_eq_countMean]
    simp_rw [(Draw.reserve_label_test (bd (q := q) (Z := Z) r) (U r m Y) Prod.fst Y (designated m) disj c _).1 cu]
    rw [Draw.pivot_mean _ cp Prod.fst Y pr (mem_filter.mpr ⟨cu,rfl⟩) W (fun i => scale*w i.val) P spec,reserve_count]
  · intro c
    exact (Draw.designated_mean _ cp Prod.fst Y (designated m) (fun _ => rfl) lam (q.choose r)
      (multiplicity m Y cap) (fun i => (sz i).le) W _ P spec pp c).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast star_bound Z c.1) (by positivity))

end DesignThresholds.Bulk.Partite
