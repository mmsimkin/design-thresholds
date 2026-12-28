module

public import DesignThresholds.DependentPhysicalBalls
public import DesignThresholds.DependentPhysicalPairs
public import DesignThresholds.BulkScale

@[expose] public section

/-! The sampled action geometry is ready outside the inverse-power error
and the explicit event of too few eligible main blocks for repair. -/
noncomputable section
namespace DesignThresholds.Dependent
open Finset Bulk Bulk.Draw Bulk.Product Filter
open scoped Classical

private theorem charge {n : ℕ} (np : 0<(n:ℝ)) (r : ℕ) {s K : ℕ} (cap : s≤K*n^r) (a : ℝ) :
    (s:ℝ)*(n:ℝ)^(-((r:ℝ)+a))≤K*(n:ℝ)^(-a) := by
  have h := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ).mpr cap) (Real.rpow_nonneg np.le (-((r:ℝ)+a)))
  push_cast at h
  apply h.trans_eq
  rw [mul_assoc,←Real.rpow_natCast (n:ℝ) r,←Real.rpow_add np]
  ring_nf

theorem uniform_window (d lam r b K : ℕ) (hd : 0<d) (hl : 0<lam) {a ξ β A θ : ℝ}
    (ap : 0≤a) (xp : 0<ξ) (xs : ξ≤1/4) (bp : 0<β) (An : 0≤A) (tp : 0<θ)
    (size : 2*(r:ℝ)+a<b) :
    ∀ᶠ n : ℕ in atTop,∀ {E F C X : Type} [Fintype E] [DecidableEq E] [DecidableEq F] [DecidableEq C]
      (bd : E→Finset F) (U : Finset C) (face : C→F) (Y roots : Finset F),
    (∀i,bd i⊆roots) → U.image face⊆roots → Y⊆roots → roots.card≤K*n^r →
    ∀ (W : ActionWeights (fun i=>Action (bd i) (Draw.fiber U face) face Y)) (v pick : F→C),
    (∀f,face (v f)=f) → (∀f,face (pick f)=f) → Disjoint U (Y.image v) →
    ∀ eligible : E→Prop,(∀i,eligible i → ∀f∈bd i,pick f∈U) →
    (∀i,(bd i).card=d) → (∀f,(Draw.fiber U face f).card≤lam) →
    ∀{w : X→ℝ} {T : Finset X},(∀x∈T,0≤w x) → ∀ (M : X→Finset E) {p t : ℝ},0≤p → 0≤t → Upper w T M univ p →
    (∀f∈roots,p*(Product.star bd f).card≤A*Real.log n) → (∀f,∑i∈Product.star bd f,W.aux i≤A*Real.log n) →
    (∀i,W.aux i≤t) →
    (∀z∈pairs roots,(p+t)*((univ.filter (fun i=>z.1∈bd i ∧ z.2∈bd i)).card:ℝ)≤A*Real.log n/n) →
    (∀c∈Y.image v,countMean W.law (test (fun i=>resSides (bd i) (Draw.fiber U face) face Y v c))≤(bulkScale n:ℝ)^(1-ξ/2)/2) →
    (∀c∈U,|degreeMean W.law (fun _ o=>ordLabels v o) c-((bulkScale n:ℝ)-(bulkScale n:ℝ)^(3/4:ℝ)/2)|≤(bulkScale n:ℝ)^(3/4:ℝ)/8) →
    (∀c∈U,β*(bulkScale n:ℝ)^(1-ξ/2)≤degreeMean W.law (fun _ o=>resLabels v o) c ∧
      degreeMean W.law (fun _ o=>resLabels v o) c≤2*bulkScale n) →
    jointMass w T W.law (fun x y=>¬RealizedReady bd U face Y W v pick eligible ((bulkScale n:ℝ)^(1/4:ℝ))
      d b (ballSize n) lam (bulkScale n) ξ (mark (M x) y))≤
    mass w T*(3*K+K^2:ℕ)*(n:ℝ)^(-a)+jointMass w T W.law (fun x y=>∃f∈U.image face,
      ((hits bd (((M x)\ActionWeights.auxSample y).filter eligible) f).card:ℝ)≤θ*Real.log n) := by
  let R := (r:ℝ)+a
  have rn : 0≤R := add_nonneg (Nat.cast_nonneg _) ap
  let coef := mainCap A R+A
  have co : 0≤coef := add_nonneg (main_cap_nonneg An rn) An
  filter_upwards [repair_scale d b lam tp xp xs bp,exceptional_ball_rate hd hl co (r:ℝ) a,
    actual_pairs (A:=A) (by positivity : 0≤2*(r:ℝ)+a) b size,reserve_cap_tilt xp R,eventually_ge_atTop (1:ℕ)] with n budget ball pairsLaw reserve hn
  intro E F C X _ _ _ _ bd U face Y roots inside ulive ylive nr W v pick vbase pbase disj eligible pos width mult
    w T nn M p t pp tp' upper main aux small pair rm om pm
  let D := (bulkScale n:ℝ)
  let u := D^(1/4:ℝ)
  let k := ballSize n
  obtain ⟨done,big,codeg,repair,avail,piv⟩ := budget
  have dp : 0<D := zero_lt_one.trans_le done
  have up : 1≤u := Real.one_le_rpow done (by norm_num)
  have u3 : u^3=D^(3/4:ℝ) := by dsimp [u];rw [←Real.rpow_mul_natCast dp.le];norm_num
  have u4 : u^4=D := by dsimp [u];rw [←Real.rpow_mul_natCast dp.le];norm_num
  let N := mass w T
  let err := (n:ℝ)^(-a)
  have wn : 0≤N := mass_nonneg nn
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have maxO (c) (hc : c∈U) : degreeMean W.law (fun _ o=>ordLabels v o) c≤2*u^4 := by
    have h := (abs_le.mp (om c hc)).2
    change _-(D-D^(3/4:ℝ)/2)≤D^(3/4:ℝ)/8 at h
    rw [←u3] at h
    rw [u4];linarith only [h,dp,pow_nonneg (zero_le_one.trans up) 3]
  have bh := actual_balls nn M pp upper bd roots inside U face Y W v hd (fun i=>(width i).le) mult hn An rn An
    main aux up (u3 ▸ big) maxO (fun c hc=>u4 ▸ (pm c hc).2) (k:=k)
  have cd := pairsLaw nn M pp tp' upper W small bd roots pair
  let rs (c : C) := test (fun i=>resSides (bd i) (Draw.fiber U face) face Y v c)
  obtain ⟨tv,tvp,res⟩ := reserve
  have rsBound := simultaneous_counts W.law (Y.image v) rs (fun _=>tv) (fun _=>D)
    (fun c y=>D≤((sampled (rs c) y).card:ℝ)) (fun _ _ _ h=>mul_le_mul_of_nonneg_left h tvp)
  have vv := rsBound.trans (sum_le_sum (g:=fun _=>(n:ℝ)^(-R)) (fun c hc=>res _
    (sum_nonneg fun i _=>sum_nonneg fun o _=>W.law.nonneg i o) (rm c hc)))
  simp only [sum_const,nsmul_eq_mul] at vv
  have rootCharge := charge np r nr a
  have sides := vv.trans (charge np r (card_image_le.trans ((card_le_card ylive).trans nr)) a)
  have pairSize : (pairs roots).card≤K^2*n^(2*r) := by
    unfold Draw.pairs
    apply (card_le_card (filter_subset ..)).trans
    rw [card_product,show 2*r=r+r by omega,pow_add]
    simpa only [sq,mul_mul_mul_comm] using Nat.mul_le_mul nr nr
  have pairCharge := charge np (2*r) pairSize a
  push_cast at pairCharge
  let term := (1+(d:ℝ)*((2*k:ℕ)+coef*Real.log n))^(2*k)*(((3*lam:ℕ):ℝ)^k*Real.exp (-(k:ℝ)*u^2/(65536*d)))
  have lp : 0≤Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have termN : 0≤term := by dsimp [term];positivity
  have per : (roots.card:ℝ)*term≤K*err := by
    apply le_trans _ (mul_le_mul_of_nonneg_left ball (Nat.cast_nonneg K))
    change _≤(K:ℝ)*((n:ℝ)^(r:ℝ)*term)
    calc _ ≤ ((K:ℝ)*(n:ℝ)^r)*term := mul_le_mul_of_nonneg_right (by exact_mod_cast nr : (roots.card:ℝ)≤(K:ℝ)*(n:ℝ)^r) termN
         _ = _ := by rw [Real.rpow_natCast,mul_assoc (K:ℝ)]
  let L (x : X) (y : ∀i,Flag bd U face Y i) := badBall bd roots (badFaces W v u y) (M x) (ActionWeights.auxSample y) k
  let P (x : X) (y : ∀i,Flag bd U face Y i) := highPair bd roots (M x) (ActionWeights.auxSample y) b
  have ballPaid : jointMass w T W.law L≤2*N*(K:ℝ)*err := by
    apply bh.trans
    change N*((roots.card:ℝ)*term)+roots.card*(N*(n:ℝ)^(-R))≤_
    linarith only [mul_le_mul_of_nonneg_left per wn,mul_le_mul_of_nonneg_left rootCharge wn]
  have pairPaid : jointMass w T W.law P≤N*(K:ℝ)^2*err := by
    apply cd.trans
    change _≤N*(K:ℝ)^2*((n:ℝ)^(-a))
    linarith only [mul_le_mul_of_nonneg_left pairCharge wn]
  have ready := readiness_mass nn M bd U face Y roots inside ulive W v pick vbase pbase disj eligible pos width mult
    up u3.symm (fun c hc=>u3 ▸ om c hc) (fun c hc=>u3 ▸ piv.trans (pm c hc).1) repair codeg
  apply ready.trans
  let A (x : X) (y : ∀i,Flag bd U face Y i) := ∃f∈U.image face,((hits bd (((M x)\ActionWeights.auxSample y).filter eligible) f).card:ℝ)≤θ*Real.log n
  have short : jointMass w T W.law (fun x y=>scarce bd (U.image face) (M x) (ActionWeights.auxSample y) eligible ((k+k*lam*d)*b))≤jointMass w T W.law A := by
    unfold jointMass;apply sum_le_sum;intro x hx
    apply mul_le_mul_of_nonneg_left _ (nn x hx)
    apply prob_le_of_imp
    rintro y ⟨f,hf,low⟩
    exact ⟨f,hf,(Nat.cast_le (α:=ℝ).mpr low).trans avail⟩
  change jointMass w T W.law L+_+jointMass w T W.law P+N*_≤N*_*err+jointMass w T W.law A
  push_cast
  linarith only [ballPaid,pairPaid,short,mul_le_mul_of_nonneg_left sides wn]

end DesignThresholds.Dependent
