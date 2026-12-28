module

public import DesignThresholds.BulkBadFaces
public import DesignThresholds.BulkCountRates

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! A single categorical realization satisfies all numerical and geometric
bulk conditions outside an explicit sum of four finite product tails. -/
noncomputable section
open Classical Finset
namespace DesignThresholds.Bulk.Draw
variable {E F C : Type*} [Fintype E] [DecidableEq E] [DecidableEq F] [DecidableEq C]

abbrev RealizedReady (bd : E → Finset F) (U : Finset C) (face : C → F) (Y : Finset F)
    (W : ActionWeights (fun i => Action (bd i) (fiber U face) face Y)) (v pick : F → C)
    (eligible : E → Prop) (u : ℝ) (d b k lam : ℕ) (D ξ : ℝ)
    (x : ∀ i,Outcome (Action (bd i) (fiber U face) face Y)) : Prop :=
  Ready bd face pick (fun i => labels v (x i)) U (Y.image v) (badFaces W v u x)
    (ActionWeights.mainSample x ∪ ActionWeights.auxSample x) (repairSample x eligible)
    (ordinarySample x) (reserveSample x) d b k lam D ξ

def pairs (roots : Finset F) := (roots ×ˢ roots).filter (fun z => z.1≠z.2)

omit [Fintype E] [DecidableEq E] [DecidableEq F] in
private theorem near_outside (bd : E → Finset F) (S : Finset E) (roots : Finset F)
    (inside : ∀ i, bd i ⊆ roots) {a b : F} (out : a∉roots) (adj : NearTwo bd S a b) : a=b := by
  have step {c : F} (h : Near bd S a c) : a=c := by
    rcases h with eq | ⟨i,_,hi,_⟩
    · exact eq
    · exact (out (inside i hi)).elim
  obtain ⟨g,ag,gb⟩ := adj
  obtain rfl := step ag
  exact step gb

omit [DecidableEq E] in
theorem sampled_side {bd : E → Finset F} (U : Finset C) (face : C → F) (Y : Finset F)
    (v : F → C) (disj : Disjoint U (Y.image v)) (c : C) (cv : c∈Y.image v)
    (x : ∀ i,Outcome (Action (bd i) (fiber U face) face Y)) :
    Product.sampled (test (fun i => resSides (bd i) (fiber U face) face Y v c)) x =
      hits (fun i => labels v (x i)) (reserveSample x) c := by
  ext i
  simp only [Product.sampled,hits,reserveSample,mem_filter,mem_univ,true_and]
  rw [← (reserve_label_test bd U face Y v disj c i).2 cv]
  by_cases h : suppliesRes (x i) <;> simp [resLabels,h]

/-- The four possible failures of the deterministic bulk packing tests on one draw. -/
theorem readiness_cases (bd : E → Finset F) (U : Finset C) (face : C → F) (Y roots : Finset F)
    (inside : ∀ i,bd i⊆roots) (ulive : U.image face⊆roots)
    (W : ActionWeights (fun i => Action (bd i) (fiber U face) face Y)) (v pick : F → C)
    (vBase : ∀ f,face (v f)=f) (pickBase : ∀ f,face (pick f)=f) (disj : Disjoint U (Y.image v))
    (eligible : E → Prop) (pos : ∀ i, eligible i → ∀ f ∈ bd i,pick f∈U)
    {d b k lam : ℕ} (width : ∀ i,(bd i).card=d) (mult : ∀ f,(fiber U face f).card ≤ lam)
    {u D ξ : ℝ} (hu : 1≤u) (scale : D^(3/4:ℝ)=u^3)
    (ordMean : ∀ c∈U,|Product.degreeMean W.law (fun _ o => ordLabels v o) c - (D-u^3/2)| ≤ u^3/8)
    (rLower : ∀ c∈U,D^(1-ξ)+u^3/8 ≤ Product.degreeMean W.law (fun _ o => resLabels v o) c)
    (repair : ((k+k*lam*d)*b:ℕ) ≤ D^(3/4:ℝ)/4) (codeg : (b:ℝ) ≤ D^(3/4:ℝ)) :
    let av (f : F) (i : E) := availableTest (A := Action (bd i) (fiber U face) face Y) (eligible i ∧ f∈bd i)
    let cd (p : F×F) (i : E) := if p.1∈bd i ∧ p.2∈bd i then unionTest (A := Action (bd i) (fiber U face) face Y) else ∅
    let rs (c : C) := test (fun i => resSides (bd i) (fiber U face) face Y v c)
    ∀x,¬RealizedReady bd U face Y W v pick eligible u d b k lam D ξ x →
    (((∃ f∈roots,k≤((badFaces W v u x).filter (fun g=>NearTwo bd (ActionWeights.mainSample x∪ActionWeights.auxSample x) f g)).card) ∨
      (∃f∈U.image face,(Product.sampled (av f) x).card≤(k+k*lam*d)*b)) ∨
      (∃p∈pairs roots,b≤(Product.sampled (cd p) x).card)) ∨
      (∃c∈Y.image v,D≤((Product.sampled (rs c) x).card:ℝ)) := by
  intro av cd rs
  let S (x : ∀ i,Outcome (Action (bd i) (fiber U face) face Y)) := ActionWeights.mainSample x ∪ ActionWeights.auxSample x
  let L (x) := ∃ f∈roots,k ≤ ((badFaces W v u x).filter (fun g => NearTwo bd (S x) f g)).card
  let A (x) := ∃ f∈U.image face,(Product.sampled (av f) x).card ≤ (k+k*lam*d)*b
  let P (x) := ∃ p∈pairs roots,b ≤ (Product.sampled (cd p) x).card
  let V (x) := ∃ c∈Y.image v,D ≤ ((Product.sampled (rs c) x).card:ℝ)
  have cover (x) (fail : ¬RealizedReady bd U face Y W v pick eligible u d b k lam D ξ x) : ((L x ∨ A x) ∨ P x) ∨ V x := by
    by_contra h
    push Not at h
    obtain ⟨⟨⟨hl,ha⟩,hp⟩,hv⟩ := h
    apply fail
    apply ready_of_tests bd U face Y v pick vBase pickBase disj eligible pos x (badFaces W v u x) width mult _ _ _ repair codeg
      (outside_regular_window W v (zero_le_one.trans hu) scale ordMean rLower x) _
    · intro f
      by_cases fin : f∈roots
      · exact le_of_lt (lt_of_not_ge (fun b => hl ⟨f,fin,b⟩))
      · have emp : ((badFaces W v u x).filter (fun g => NearTwo bd (S x) f g))=∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro g hg
          obtain ⟨bg,near⟩ := mem_filter.mp hg
          obtain rfl := near_outside bd (S x) roots inside fin near
          exact fin (ulive (mem_filter.mp bg).1)
        change _ ≤ k; rw [show _ = _ from emp]; simp
    · intro f g ne
      by_contra large
      have positive : 0 < ((S x).filter (fun i => f∈bd i ∧ g∈bd i)).card := by
        exact (Nat.zero_le b).trans_lt (lt_of_not_ge large)
      obtain ⟨i,hi⟩ := card_pos.mp positive
      obtain ⟨_,fi,gi⟩ := mem_filter.mp hi
      apply hp ⟨(f,g),mem_filter.mpr ⟨mem_product.mpr ⟨inside i fi,inside i gi⟩,ne⟩,?_⟩
      change b ≤ (Product.sampled (fun i => if f ∈ bd i ∧ g ∈ bd i then unionTest else ∅) x).card
      rw [sampled_codegree]
      exact le_of_lt (lt_of_not_ge large)
    · intro c hc
      apply lt_of_not_ge
      intro low
      apply ha ⟨face c,mem_image_of_mem face (mem_filter.mp hc).1,?_⟩
      change (Product.sampled (fun i => availableTest (eligible i ∧ face c ∈ bd i)) x).card ≤ _
      rwa [sampled_available]
    · intro c cv
      apply le_of_lt
      apply lt_of_not_ge
      intro high
      exact hv ⟨c,cv,(sampled_side U face Y v disj c cv x).symm ▸ high⟩
  exact cover

/-- Lower availability, upper physical codegrees and upper reserve degree
are allowed separate exponential tilts. The exceptional balls use the
same flags, the same labels and the same random exceptional family. -/
theorem readiness_failure_window (bd : E → Finset F) (U : Finset C) (face : C → F) (Y roots : Finset F)
    (inside : ∀ i,bd i⊆roots) (ulive : U.image face⊆roots)
    (W : ActionWeights (fun i => Action (bd i) (fiber U face) face Y)) (v pick : F → C)
    (vBase : ∀ f,face (v f)=f) (pickBase : ∀ f,face (pick f)=f) (disj : Disjoint U (Y.image v))
    (eligible : E → Prop) (pos : ∀ i, eligible i → ∀ f ∈ bd i,pick f∈U)
    {d b k lam : ℕ} (hd : 0<d) (width : ∀ i,(bd i).card=d) (mult : ∀ f,(fiber U face f).card ≤ lam)
    {B u D ξ : ℝ} (bp : 0≤B) (hu : 1≤u) (big : 96*d ≤ u^3) (scale : D^(3/4:ℝ)=u^3)
    (starMean : ∀ f,∑ i ∈ Product.star bd f, ∑ o ∈ unionTest,W.law.p i o ≤ B)
    (ordMean : ∀ c∈U,|Product.degreeMean W.law (fun _ o => ordLabels v o) c - (D-u^3/2)| ≤ u^3/8)
    (oUpper : ∀ c∈U,Product.degreeMean W.law (fun _ o => ordLabels v o) c ≤ 2*u^4)
    (rLower : ∀ c∈U,D^(1-ξ)+u^3/8 ≤ Product.degreeMean W.law (fun _ o => resLabels v o) c)
    (rUpper : ∀ c∈U,Product.degreeMean W.law (fun _ o => resLabels v o) c ≤ 2*u^4)
    (repair : ((k+k*lam*d)*b:ℕ) ≤ D^(3/4:ℝ)/4) (codeg : (b:ℝ) ≤ D^(3/4:ℝ))
    {ta tc tv : ℝ} (hta : ta ≤ 0) (htc : 0 ≤ tc) (htv : 0 ≤ tv) :
    let av (f : F) (i : E) := availableTest (A := Action (bd i) (fiber U face) face Y) (eligible i ∧ f∈bd i)
    let cd (p : F×F) (i : E) := if p.1∈bd i ∧ p.2∈bd i then unionTest (A := Action (bd i) (fiber U face) face Y) else ∅
    let rs (c : C) := test (fun i => resSides (bd i) (fiber U face) face Y v c)
    Product.prob W.law (fun x => ¬RealizedReady bd U face Y W v pick eligible u d b k lam D ξ x) ≤
      roots.card*((1+d*((2*k:ℕ)+B))^(2*k)*(((3*lam:ℕ):ℝ)^k*Real.exp (-(k:ℝ)*u^2/(65536*d)))) +
      (∑ f ∈ U.image face,Real.exp ((Real.exp ta-1)*Product.countMean W.law (av f)-ta*(((k+k*lam*d)*b:ℕ):ℝ))) +
      (∑ p ∈ pairs roots,Real.exp ((Real.exp tc-1)*Product.countMean W.law (cd p)-tc*b)) +
      (∑ c ∈ Y.image v,Real.exp ((Real.exp tv-1)*Product.countMean W.law (rs c)-tv*D)) := by
  classical
  intro av cd rs
  let S (x : ∀ i,Outcome (Action (bd i) (fiber U face) face Y)) := ActionWeights.mainSample x ∪ ActionWeights.auxSample x
  let L (x) := ∃ f∈roots,k ≤ ((badFaces W v u x).filter (fun g => NearTwo bd (S x) f g)).card
  let A (x) := ∃ f∈U.image face,(Product.sampled (av f) x).card ≤ (k+k*lam*d)*b
  let P (x) := ∃ p∈pairs roots,b ≤ (Product.sampled (cd p) x).card
  let V (x) := ∃ c∈Y.image v,D ≤ ((Product.sampled (rs c) x).card:ℝ)
  have ball := bad_face_balls W v hd (fun i => (width i).le) mult bp hu big starMean
    oUpper rUpper roots (k := k)
  have avail := Product.simultaneous_counts W.law (U.image face) av (fun _ => ta) (fun _ => (((k+k*lam*d)*b:ℕ):ℝ))
    (fun f x => (Product.sampled (av f) x).card ≤ (k+k*lam*d)*b) (fun _ _ _ h => mul_le_mul_of_nonpos_left (Nat.cast_le.mpr h) hta)
  have code := Product.simultaneous_counts W.law (pairs roots) cd (fun _ => tc) (fun _ => (b:ℝ))
    (fun p x => b ≤ (Product.sampled (cd p) x).card) (fun _ _ _ h => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) htc)
  have reserv := Product.simultaneous_counts W.law (Y.image v) rs (fun _ => tv) (fun _ => D)
    (fun c x => D ≤ ((Product.sampled (rs c) x).card:ℝ)) (fun _ _ _ h => mul_le_mul_of_nonneg_left h htv)
  have cover := readiness_cases bd U face Y roots inside ulive W v pick vBase pickBase disj eligible pos
    width mult hu scale ordMean rLower repair codeg
  have b₁ := Product.prob_le_add W.law L A (fun x => L x ∨ A x) (fun _ h => h)
  have b₂ := Product.prob_le_add W.law (fun x => L x ∨ A x) P (fun x => (L x ∨ A x) ∨ P x) (fun _ h => h)
  have b₃ := Product.prob_le_add W.law (fun x => (L x ∨ A x) ∨ P x) V _ cover
  exact b₃.trans (add_le_add (b₂.trans (add_le_add (b₁.trans (add_le_add ball avail)) code)) reserv)

theorem readiness_failure (bd : E → Finset F) (U : Finset C) (face : C → F) (Y roots : Finset F)
    (inside : ∀ i,bd i⊆roots) (ulive : U.image face⊆roots)
    (W : ActionWeights (fun i => Action (bd i) (fiber U face) face Y)) (v pick : F → C)
    (vBase : ∀ f,face (v f)=f) (pickBase : ∀ f,face (pick f)=f) (disj : Disjoint U (Y.image v))
    (eligible : E → Prop) (pos : ∀ i, eligible i → ∀ f ∈ bd i,pick f∈U)
    {d b k lam : ℕ} (hd : 0<d) (width : ∀ i,(bd i).card=d) (mult : ∀ f,(fiber U face f).card ≤ lam)
    {B u D ξ : ℝ} (bp : 0≤B) (hu : 1≤u) (big : 96*d ≤ u^3) (scale : D^(3/4:ℝ)=u^3)
    (starMean : ∀ f,∑ i ∈ Product.star bd f, ∑ o ∈ unionTest,W.law.p i o ≤ B)
    (ordMean : ∀ c∈U,Product.degreeMean W.law (fun _ o => ordLabels v o) c = D-u^3/2)
    (oUpper : D-u^3/2 ≤ 2*u^4)
    (rLower : ∀ c∈U,D^(1-ξ)+u^3/8 ≤ Product.degreeMean W.law (fun _ o => resLabels v o) c)
    (rUpper : ∀ c∈U,Product.degreeMean W.law (fun _ o => resLabels v o) c ≤ 2*u^4)
    (repair : ((k+k*lam*d)*b:ℕ) ≤ D^(3/4:ℝ)/4) (codeg : (b:ℝ) ≤ D^(3/4:ℝ))
    {ta tc tv : ℝ} (hta : ta ≤ 0) (htc : 0 ≤ tc) (htv : 0 ≤ tv) :
    let av (f : F) (i : E) := availableTest (A := Action (bd i) (fiber U face) face Y) (eligible i ∧ f∈bd i)
    let cd (p : F×F) (i : E) := if p.1∈bd i ∧ p.2∈bd i then unionTest (A := Action (bd i) (fiber U face) face Y) else ∅
    let rs (c : C) := test (fun i => resSides (bd i) (fiber U face) face Y v c)
    Product.prob W.law (fun x => ¬RealizedReady bd U face Y W v pick eligible u d b k lam D ξ x) ≤
      roots.card*((1+d*((2*k:ℕ)+B))^(2*k)*(((3*lam:ℕ):ℝ)^k*Real.exp (-(k:ℝ)*u^2/(65536*d)))) +
      (∑ f ∈ U.image face,Real.exp ((Real.exp ta-1)*Product.countMean W.law (av f)-ta*(((k+k*lam*d)*b:ℕ):ℝ))) +
      (∑ p ∈ pairs roots,Real.exp ((Real.exp tc-1)*Product.countMean W.law (cd p)-tc*b)) +
      (∑ c ∈ Y.image v,Real.exp ((Real.exp tv-1)*Product.countMean W.law (rs c)-tv*D)) := by
  apply readiness_failure_window bd U face Y roots inside ulive W v pick vBase pickBase disj eligible pos
    hd width mult bp hu big scale starMean _ (fun c hc => (ordMean c hc).le.trans oUpper)
    rLower rUpper repair codeg hta htc htv
  intro c cu
  rw [ordMean c cu,sub_self,abs_zero]
  positivity

end DesignThresholds.Bulk.Draw
