module

public import DesignThresholds.BulkObservables
public import DesignThresholds.BulkBallRate

@[expose] public section

/-! A common random family of exceptional faces obtained from the actual
ordinary and reserve copy degrees on one physical categorical realization. -/
noncomputable section
open Classical Finset
namespace DesignThresholds.Bulk.Draw
variable {F C E : Type*} [DecidableEq F] [DecidableEq C] [Fintype E] [DecidableEq E]

def flagEdge {bd : E → Finset F} {U : Finset C} {face : C → F} {Y : Finset F}
    (v : F → C) (a : Fin 3) (i : E) (o : Outcome (Action (bd i) (fiber U face) face Y)) :=
  if a=2 then resLabels v o else ordLabels v o

def flagSign (a : Fin 3) : ℝ := if a=1 then 1 else -1

def badFaces {bd : E → Finset F} {U : Finset C} {face : C → F} {Y : Finset F}
    (W : ActionWeights (fun i => Action (bd i) (fiber U face) face Y))
    (v : F → C) (u : ℝ) (x : ∀ i,Outcome (Action (bd i) (fiber U face) face Y)) :=
  (U.image face).filter (Product.Exceptional W.law (fiber U face) (flagEdge v) flagSign u x)

omit [DecidableEq E] in
/-- Outside the same random exceptional family, every surviving U-copy has
the required ordinary degree window and the required reserve degree. -/
theorem outside_regular_window {bd : E → Finset F} {U : Finset C} {face : C → F} {Y : Finset F}
    (W : ActionWeights (fun i => Action (bd i) (fiber U face) face Y))
    (v : F → C) {u D ξ : ℝ} (up : 0 ≤ u) (scale : D^(3/4:ℝ)=u^3)
    (ordMean : ∀ c∈U,|Product.degreeMean W.law (fun _ o => ordLabels v o) c - (D-u^3/2)| ≤ u^3/8)
    (resMean : ∀ c∈U,D^(1-ξ)+u^3/8 ≤ Product.degreeMean W.law (fun _ o => resLabels v o) c)
    (x : ∀ i,Outcome (Action (bd i) (fiber U face) face Y)) :
    ∀ c∈U,face c ∉ badFaces W v u x →
      D-3*D^(3/4:ℝ)/4 ≤ (hits (fun i => labels v (x i)) (ordinarySample x) c).card ∧
      ((hits (fun i => labels v (x i)) (ordinarySample x) c).card:ℝ) ≤ D ∧
      D^(1-ξ) ≤ (hits (fun i => labels v (x i)) (reserveSample x) c).card := by
  intro c cu good
  have test (a : Fin 3) : flagSign a*(Product.degree (flagEdge v a) c x-Product.degreeMean W.law (flagEdge v a) c) < u^3/8 := by
    apply lt_of_not_ge
    intro h
    apply good
    exact mem_filter.mpr ⟨mem_image_of_mem face cu,c,mem_filter.mpr ⟨cu,rfl⟩,a,h⟩
  have lo := test 0
  have hi := test 1
  have res := test 2
  let ord (i : E) (o : Outcome (Action (bd i) (fiber U face) face Y)) := ordLabels v o
  let aux (i : E) (o : Outcome (Action (bd i) (fiber U face) face Y)) := resLabels v o
  have e₀ : flagEdge v (0:Fin 3) = ord := by funext i o; simp [flagEdge,ord,show (0:Fin 3)≠2 by decide]
  have e₁ : flagEdge v (1:Fin 3) = ord := by funext i o; simp [flagEdge,ord,show (1:Fin 3)≠2 by decide]
  have e₂ : flagEdge v (2:Fin 3) = aux := by funext i o; simp [flagEdge,aux]
  rw [e₀,show flagSign 0 = -1 by simp [flagSign],ord_degree v x c] at lo
  rw [e₁,show flagSign 1 = 1 by simp [flagSign],ord_degree v x c] at hi
  rw [e₂,show flagSign 2 = -1 by simp [flagSign,show (2:Fin 3)≠1 by decide],res_degree v x c] at res
  obtain ⟨minimum,maximum⟩ := abs_le.mp (ordMean c cu)
  rw [scale]
  exact ⟨by linarith only [lo,minimum,pow_nonneg up 3],by linarith only [hi,maximum,pow_nonneg up 3],by linarith only [res,resMean c cu]⟩

omit [DecidableEq E] in
/-- Outside the same random exceptional family, every surviving U-copy has
the required ordinary degree window and the required reserve degree. -/
theorem outside_regular {bd : E → Finset F} {U : Finset C} {face : C → F} {Y : Finset F}
    (W : ActionWeights (fun i => Action (bd i) (fiber U face) face Y))
    (v : F → C) {u D ξ : ℝ} (up : 0 ≤ u) (scale : D^(3/4:ℝ)=u^3)
    (ordMean : ∀ c∈U,Product.degreeMean W.law (fun _ o => ordLabels v o) c = D-u^3/2)
    (resMean : ∀ c∈U,D^(1-ξ)+u^3/8 ≤ Product.degreeMean W.law (fun _ o => resLabels v o) c)
    (x : ∀ i,Outcome (Action (bd i) (fiber U face) face Y)) :
    ∀ c∈U,face c ∉ badFaces W v u x →
      D-3*D^(3/4:ℝ)/4 ≤ (hits (fun i => labels v (x i)) (ordinarySample x) c).card ∧
      ((hits (fun i => labels v (x i)) (ordinarySample x) c).card:ℝ) ≤ D ∧
      D^(1-ξ) ≤ (hits (fun i => labels v (x i)) (reserveSample x) c).card := by
  apply outside_regular_window W v up scale _ resMean x
  intro c cu
  rw [ordMean c cu, sub_self, abs_zero]
  positivity

omit [DecidableEq E] [Fintype E] in
theorem width_flags {bd : E → Finset F} {U : Finset C} {face : C → F} {Y : Finset F}
    (v : F → C) (i : E) (o : Outcome (Action (bd i) (fiber U face) face Y)) (a : Fin 3) :
    (flagEdge v a i o).card ≤ (bd i).card := by
  have word (w : words (bd i) (fiber U face)) : (ordinaryEdge w).card ≤ (bd i).card := by
    simpa using! (card_image_le (s := univ) (f := w.val))
  have pivot (p : pivots (bd i) (fiber U face) face Y) : (reserveEdge v p).card ≤ (bd i).card := by
    obtain ⟨f,hf,mm⟩ := mem_biUnion.mp (mem_filter.mp p.property).1
    have fp : face p.val∈bd i := (mem_filter.mp mm).2 ▸ hf
    apply (card_insert_le ..).trans
    have a := (card_image_le (s := (bd i).erase (face p.val)) (f := v))
    rw [card_erase_of_mem fp] at a
    have one := card_pos.mpr ⟨_,fp⟩
    omega
  rcases o with ⟨b,(_ | (_ | (w | p)))⟩ <;> by_cases h : a=2 <;>
    simp [flagEdge,h,resLabels,ordLabels,labels,suppliesOrd,suppliesRes,word,pivot]

/-- Simultaneous bound for the actual exceptional face set in the
radius-two graph of both physical samples. The root family can be chosen
separately from the set of potential exceptional faces. -/
theorem bad_face_balls {bd : E → Finset F} {U : Finset C} {face : C → F} {Y : Finset F}
    (W : ActionWeights (fun i => Action (bd i) (fiber U face) face Y))
    (v : F → C) {d k lam : ℕ} (hd : 0 < d) (width : ∀ i,(bd i).card ≤ d)
    (cap : ∀ f,(fiber U face f).card ≤ lam) {B u : ℝ} (bp : 0 ≤ B) (hu : 1 ≤ u) (ubig : 96*d ≤ u^3)
    (starMean : ∀ f,∑ i ∈ Product.star bd f, ∑ o ∈ unionTest,W.law.p i o ≤ B)
    (meansO : ∀ c∈U,Product.degreeMean W.law (fun _ o => ordLabels v o) c ≤ 2*u^4)
    (meansR : ∀ c∈U,Product.degreeMean W.law (fun _ o => resLabels v o) c ≤ 2*u^4)
    (roots : Finset F) :
    Product.prob W.law (fun x => ∃ e∈roots, k ≤ ((badFaces W v u x).filter (fun f =>
      NearTwo bd (ActionWeights.mainSample x ∪ ActionWeights.auxSample x) e f)).card) ≤
      roots.card*((1+d*((2*k:ℕ)+B))^(2*k)*(((3*lam:ℕ):ℝ)^k*Real.exp (-(k:ℝ)*u^2/(65536*d)))) := by
  let bad := Product.Exceptional W.law (fiber U face) (flagEdge v) flagSign u
  have means (f) (c) (h : c ∈ fiber U face f) (a : Fin 3) : Product.degreeMean W.law (flagEdge v a) c ≤ 2*u^4 := by
    by_cases h₂ : a=2
    · have eq : flagEdge v a = fun i (o : Outcome (Action (bd i) (fiber U face) face Y)) => resLabels v o := by
        funext i o; simp [flagEdge,h₂]
      rw [eq]; exact meansR c (mem_filter.mp h).1
    · have eq : flagEdge v a = fun i (o : Outcome (Action (bd i) (fiber U face) face Y)) => ordLabels v o := by
        funext i o; simp [flagEdge,h₂]
      rw [eq]; exact meansO c (mem_filter.mp h).1
  have h := Product.exceptional_balls W.law bd (fun _ => unionTest) hd width bp starMean (fiber U face) face
    (fun _ _ h => (mem_filter.mp h).2) cap (flagEdge v) (fun a i o => (width_flags v i o a).trans (width i))
    flagSign (fun a => by by_cases h : a=1 <;> simp [flagSign,h]) hu ubig means
    bad (fun _ _ h => h) roots (U.image face) (k := k)
  apply (Product.prob_le_of_imp W.law _ _ ?_).trans h
  rintro x ⟨e,he,many⟩
  refine ⟨e,he,many.trans (card_le_card ?_)⟩
  intro f hf
  obtain ⟨b,near⟩ := mem_filter.mp hf
  obtain ⟨u',hbad⟩ := mem_filter.mp b
  exact mem_filter.mpr ⟨u',by simpa only [sampled_union] using And.intro near hbad⟩

end DesignThresholds.Bulk.Draw
