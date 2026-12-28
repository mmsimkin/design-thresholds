module

public import DesignThresholds.BulkJoint
public import DesignThresholds.BulkScale

@[expose] public section

/-! A uniform inverse-polynomial bound on failure of the ordinary bulk
sampling conditions. The finite host and all its input data are quantified
after the cutoff. -/
noncomputable section
open Classical Finset Filter
namespace DesignThresholds.Bulk.Draw

private theorem count_nonneg {E : Type*} [Fintype E] {Ω : E → Type*} [∀ i,Fintype (Ω i)]
    (W : Product.Law Ω) (test : ∀ i,Finset (Ω i)) : 0 ≤ Product.countMean W test :=
  Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun o _ => W.nonneg i o))

private theorem charge {I : Type*} (S : Finset I) (p : I → ℝ) {n : ℕ} (hn : 1 ≤ n) (r : ℕ)
    {a γ δ : ℝ} (close : γ ≤ δ) {M : ℕ} (size : S.card ≤ M*n^r)
    (tiny : ∀ i∈S,p i ≤ (n:ℝ)^(-((r:ℝ)+a+δ))) : ∑ i ∈ S,p i ≤ M*(n:ℝ)^(-(a+γ)) := by
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have pos := zero_lt_one.trans_le one
  apply (sum_le_sum tiny).trans
  rw [sum_const,nsmul_eq_mul]
  calc _ ≤ (M*(n:ℝ)^r)*(n:ℝ)^(-((r:ℝ)+a+δ)) := by gcongr; exact_mod_cast size
       _ = M*(n:ℝ)^(-(a+δ)) := by rw [mul_assoc,← Real.rpow_natCast,← Real.rpow_add pos]; congr 2; ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one (by linarith only [close])) (Nat.cast_nonneg _)

/-- The only sample-dependent object in the conclusion is the actual draw.
The hypotheses concern deterministic geometry and the single-coordinate means
of availability, pair, auxiliary ordinary and pivot/side reserve tests. -/
theorem uniform_readiness_window (d lam r b K : ℕ) (hd : 0<d) (hl : 0<lam) {a slack ξ β A : ℝ}
    (ha : 0≤a) (hs : 0<slack) (hξ : 0<ξ) (hh : ξ≤1/4) (hβ : 0<β) (hA : 0≤A)
    (bsize : 2*r+a+1 < b) :
    ∀ᶠ n : ℕ in atTop, ∀ {E F C : Type*} [Fintype E] [DecidableEq E] [DecidableEq F] [DecidableEq C]
    (bd : E → Finset F) (U : Finset C) (face : C → F) (Y roots : Finset F),
    (∀ i,bd i⊆roots) → U.image face⊆roots → Y⊆roots → roots.card ≤ K*n^r →
    ∀ (W : ActionWeights (fun i => Action (bd i) (fiber U face) face Y)) (v pick : F → C),
    (∀ f,face (v f)=f) → (∀ f,face (pick f)=f) → Disjoint U (Y.image v) →
    ∀ eligible : E → Prop, (∀ i,eligible i → ∀ f∈bd i,pick f∈U) →
    (∀ i,(bd i).card=d) → (∀ f,(fiber U face f).card≤lam) →
    (∀ f,∑ i∈Product.star bd f,∑ o∈unionTest,W.law.p i o ≤ A*Real.log n) →
    (∀ f∈U.image face, (r+a+slack)*Real.log n ≤ Product.countMean W.law (fun i => availableTest (eligible i ∧ f∈bd i))) →
    (∀ p∈pairs roots, Product.countMean W.law (fun i => if p.1∈bd i ∧ p.2∈bd i then unionTest else ∅) ≤ A*Real.log n/n) →
    (∀ c∈Y.image v,Product.countMean W.law (test (fun i => resSides (bd i) (fiber U face) face Y v c)) ≤ (bulkScale n:ℝ)^(1-ξ/2)/2) →
    (∀ c∈U,|Product.degreeMean W.law (fun _ o => ordLabels v o) c - ((bulkScale n:ℝ)-(bulkScale n:ℝ)^(3/4:ℝ)/2)| ≤ (bulkScale n:ℝ)^(3/4:ℝ)/8) →
    (∀ c∈U,β*(bulkScale n:ℝ)^(1-ξ/2) ≤ Product.degreeMean W.law (fun _ o => resLabels v o) c ∧
      Product.degreeMean W.law (fun _ o => resLabels v o) c ≤ 2*bulkScale n) →
    Product.prob W.law (fun x => ¬RealizedReady bd U face Y W v pick eligible
      ((bulkScale n:ℝ)^(1/4:ℝ)) d b (ballSize n) lam (bulkScale n) ξ x) ≤
      (3*K+K^2:ℕ)*(n:ℝ)^(-(a+min 1 (slack/2))) := by
  let γ := min 1 (slack/2)
  obtain ⟨θ,ta,pt,tn,avail⟩ := Product.available_tilt (r+a) slack (by positivity) hs
  have hc := Product.codegree_tilt A ((2*r:ℕ)+a+1) (by positivity) b (by push_cast; exact bsize)
  filter_upwards [hc,Product.reserve_cap_tilt hξ (r+a+1),exceptional_ball_rate hd hl hA r (a+γ),
    repair_scale d b lam pt hξ hh hβ,eventually_ge_atTop (1:ℕ)] with n hc hr ball budget hn
  obtain ⟨tc,tcp,code⟩ := hc
  obtain ⟨tv,tvp,res⟩ := hr
  intro E F C _ _ _ _ bd U face Y roots inside ulive ys nr W v pick vbase pbase disj eligible pos
    width mult starMean am cm rm om pm
  let D := (bulkScale n:ℝ)
  let u := D^(1/4:ℝ)
  let k := ballSize n
  obtain ⟨done,big,codeg,repair,avai,piv⟩ := budget
  have dp : 0<D := zero_lt_one.trans_le done
  have up : 1≤u := Real.one_le_rpow done (by norm_num)
  have u3 : u^3=D^(3/4:ℝ) := by dsimp [u]; rw [← Real.rpow_mul_natCast dp.le]; norm_num
  have u4 : u^4=D := by dsimp [u]; rw [← Real.rpow_mul_natCast dp.le]; norm_num
  have n1 : 1≤(n:ℝ) := by exact_mod_cast hn
  let error := (n:ℝ)^(-(a+γ))
  have joint := readiness_failure_window bd U face Y roots inside ulive W v pick vbase pbase disj eligible pos hd width mult
    (mul_nonneg hA (Real.log_nonneg n1)) up (u3 ▸ big) u3.symm starMean (fun c hc => by simpa only [u3] using om c hc)
    (fun c hc => by
      have hh := (abs_le.mp (om c hc)).2
      change _ - (D-D^(3/4:ℝ)/2) ≤ D^(3/4:ℝ)/8 at hh
      rw [← u3] at hh
      rw [u4]; linarith only [hh,dp,pow_nonneg (zero_le_one.trans up) 3])
    (fun c h => by rw [u3]; exact piv.trans (pm c h).1) (fun c h => by rw [u4]; exact (pm c h).2) repair codeg tn tcp tvp
  let ballTerm := (1+(d:ℝ)*((2*k:ℕ)+A*Real.log n))^(2*k)*(((3*lam:ℕ):ℝ)^k*Real.exp (-(k:ℝ)*u^2/(65536*d)))
  have ball' : roots.card*ballTerm ≤ K*error := by
    apply le_trans _ (mul_le_mul_of_nonneg_left ball (Nat.cast_nonneg K))
    change _ ≤ (K:ℝ)*( (n:ℝ)^(r:ℝ)*ballTerm)
    rw [←mul_assoc (K:ℝ),Real.rpow_natCast]
    apply mul_le_mul_of_nonneg_right _ (by dsimp [ballTerm]; positivity [Real.log_nonneg n1])
    exact_mod_cast nr
  have av' := charge (U.image face) (fun f => Real.exp ((Real.exp ta-1)*Product.countMean W.law (fun i =>
    availableTest (eligible i ∧ f∈bd i))-ta*(((k+k*lam*d)*b:ℕ):ℝ))) hn r (a := a) (min_le_right 1 (slack/2))
    ((card_le_card ulive).trans nr) (fun f h => avail n hn _ _ (am f h) avai)
  have pairsSize : (pairs roots).card ≤ K^2*n^(2*r) := by
    unfold pairs
    apply (card_le_card (filter_subset ..)).trans
    rw [card_product,show 2*r=r+r by omega,pow_add]
    simpa only [sq,mul_mul_mul_comm] using Nat.mul_le_mul nr nr
  have cd' := charge (pairs roots) (fun p => Real.exp ((Real.exp tc-1)*Product.countMean W.law (fun i =>
    if p.1∈bd i ∧ p.2∈bd i then unionTest else ∅)-tc*b)) hn (2*r) (a := a) (min_le_left 1 (slack/2)) pairsSize
    (fun p hp => code _ (count_nonneg ..) (cm p hp))
  have rt' := charge (Y.image v) (fun c => Real.exp ((Real.exp tv-1)*Product.countMean W.law
    (test (fun i => resSides (bd i) (fiber U face) face Y v c))-tv*D)) hn r (a := a) (min_le_left 1 (slack/2))
    (card_image_le.trans ((card_le_card ys).trans nr)) (fun c h => res _ (count_nonneg ..) (rm c h))
  exact joint.trans ((add_le_add (add_le_add (add_le_add ball' av') cd') rt').trans_eq (by dsimp only [error,γ]; push_cast; ring))

theorem uniform_readiness (d lam r b : ℕ) (hd : 0<d) (hl : 0<lam) {a slack ξ β A : ℝ}
    (ha : 0≤a) (hs : 0<slack) (hξ : 0<ξ) (hh : ξ≤1/4) (hβ : 0<β) (hA : 0≤A)
    (bsize : 2*r+a+1 < b) :
    ∀ᶠ n : ℕ in atTop, ∀ {E F C : Type*} [Fintype E] [DecidableEq E] [DecidableEq F] [DecidableEq C]
    (bd : E → Finset F) (U : Finset C) (face : C → F) (Y roots : Finset F),
    (∀ i,bd i⊆roots) → U.image face⊆roots → Y⊆roots → roots.card ≤ n^r →
    ∀ (W : ActionWeights (fun i => Action (bd i) (fiber U face) face Y)) (v pick : F → C),
    (∀ f,face (v f)=f) → (∀ f,face (pick f)=f) → Disjoint U (Y.image v) →
    ∀ eligible : E → Prop, (∀ i,eligible i → ∀ f∈bd i,pick f∈U) →
    (∀ i,(bd i).card=d) → (∀ f,(fiber U face f).card≤lam) →
    (∀ f,∑ i∈Product.star bd f,∑ o∈unionTest,W.law.p i o ≤ A*Real.log n) →
    (∀ f∈U.image face, (r+a+slack)*Real.log n ≤ Product.countMean W.law (fun i => availableTest (eligible i ∧ f∈bd i))) →
    (∀ p∈pairs roots, Product.countMean W.law (fun i => if p.1∈bd i ∧ p.2∈bd i then unionTest else ∅) ≤ A*Real.log n/n) →
    (∀ c∈Y.image v,Product.countMean W.law (test (fun i => resSides (bd i) (fiber U face) face Y v c)) ≤ (bulkScale n:ℝ)^(1-ξ/2)/2) →
    (∀ c∈U,Product.degreeMean W.law (fun _ o => ordLabels v o) c = (bulkScale n:ℝ)-(bulkScale n:ℝ)^(3/4:ℝ)/2) →
    (∀ c∈U,β*(bulkScale n:ℝ)^(1-ξ/2) ≤ Product.degreeMean W.law (fun _ o => resLabels v o) c ∧
      Product.degreeMean W.law (fun _ o => resLabels v o) c ≤ 2*bulkScale n) →
    Product.prob W.law (fun x => ¬RealizedReady bd U face Y W v pick eligible
      ((bulkScale n:ℝ)^(1/4:ℝ)) d b (ballSize n) lam (bulkScale n) ξ x) ≤
      4*(n:ℝ)^(-(a+min 1 (slack/2))) := by
  filter_upwards [uniform_readiness_window d lam r b 1 hd hl ha hs hξ hh hβ hA bsize] with n bound
  intro E F C iE dE dF dC bd U face Y roots inside live yr nr W v pick vr pr disj eligible pos
    size mult star av pair side ord pivot
  simpa only [Nat.mul_one,one_pow, Nat.cast_ofNat] using!
    bound bd U face Y roots inside live yr (by simpa only [one_mul] using nr) W v pick vr pr
      disj eligible pos size mult star av pair side (fun c hc => by rw [ord c hc,sub_self,abs_zero];positivity) pivot

end DesignThresholds.Bulk.Draw
