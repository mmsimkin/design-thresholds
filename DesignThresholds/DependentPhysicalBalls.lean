module

public import DesignThresholds.DependentReadiness
public import DesignThresholds.BulkBallRate

@[expose] public section

/-! The actual exceptional family of labelled ordinary and reserve actions
has bounded radius-two intersections in the physical union. -/
noncomputable section
namespace DesignThresholds.Dependent
open Finset Bulk Bulk.Draw Bulk.Product Filter
open scoped Classical
variable {X E F C : Type*} [Fintype E] [DecidableEq E] [DecidableEq F] [DecidableEq C]

theorem actual_balls {w : X→ℝ} {T : Finset X} (nn : ∀x∈T,0≤w x) (M : X→Finset E) {p : ℝ}
    (pp : 0≤p) (upper : Upper w T M univ p)
    (bd : E→Finset F) (roots : Finset F) (inside : ∀i,bd i⊆roots)
    (U : Finset C) (face : C→F) (Y : Finset F) (W : ActionWeights (fun i=>Action (bd i) (Draw.fiber U face) face Y))
    (v : F→C) {d k lam : ℕ} (hd : 0<d) (width : ∀i,(bd i).card≤d) (cap : ∀f,(Draw.fiber U face f).card≤lam)
    {n : ℕ} (np : 1≤n) {A R B : ℝ} (ap : 0≤A) (rp : 0≤R) (bp : 0≤B)
    (mean : ∀f∈roots,p*((star bd f).card:ℝ)≤A*Real.log n)
    (aux : ∀f,∑i∈star bd f,W.aux i≤B*Real.log n)
    {u : ℝ} (hu : 1≤u) (big : 96*d≤u^3)
    (meansO : ∀c∈U,degreeMean W.law (fun _ o=>ordLabels v o) c≤2*u^4)
    (meansR : ∀c∈U,degreeMean W.law (fun _ o=>resLabels v o) c≤2*u^4) :
    jointMass w T W.law (fun x y=>badBall bd roots (badFaces W v u y) (M x) (ActionWeights.auxSample y) k)≤
      mass w T*(roots.card*((1+d*((2*k:ℕ)+(mainCap A R+B)*Real.log n))^(2*k)*
        (((3*lam:ℕ):ℝ)^k*Real.exp (-(k:ℝ)*u^2/(65536*d)))))+roots.card*(mass w T*(n:ℝ)^(-R)) := by
  let test := fun i=>auxTest (A:=Action (bd i) (Draw.fiber U face) face Y)
  let bad := Product.Exceptional W.law (Draw.fiber U face) (flagEdge v) flagSign u
  have means (f c) (m : c∈Draw.fiber U face f) (a : Fin 3) : degreeMean W.law (flagEdge v a) c ≤ 2*u^4 := by
    by_cases h : a=2
    · have eq : flagEdge v a = fun i (o : Flag bd U face Y i)=>resLabels v o := by funext i o;simp [flagEdge,h]
      rw [eq]; exact meansR c (mem_filter.mp m).1
    · have eq : flagEdge v a = fun i (o : Flag bd U face Y i)=>ordLabels v o := by funext i o;simp [flagEdge,h]
      rw [eq]; exact meansO c (mem_filter.mp m).1
  have h := joint_exceptional_balls W.law nn upper pp bd roots (U.image face) inside test hd width np ap rp bp
    (fun f hf=>by simpa only [univ_inter] using mean f hf)
    (fun f=>(sum_congr rfl (fun i _=>aux_mass W i)).trans_le (aux f))
    (Draw.fiber U face) face (fun _ _ hf=>(mem_filter.mp hf).2) cap (flagEdge v)
    (fun a i o=>(width_flags v i o a).trans (width i)) flagSign (fun a=>by by_cases b : a=1 <;> simp [flagSign,b])
    hu big means bad (fun _ _ yes=>yes) (k:=k)
  apply le_trans _ h
  unfold jointMass
  apply sum_le_sum
  intro x hx
  apply mul_le_mul_of_nonneg_left _ (nn x hx)
  apply prob_le_of_imp
  rintro y ⟨e,he,high⟩
  refine ⟨e,he,high.trans (card_le_card ?_)⟩
  intro f hf
  obtain ⟨hit,near⟩ := mem_filter.mp hf
  obtain ⟨live,flag⟩ := mem_filter.mp hit
  exact mem_filter.mpr ⟨live,by simpa only [test,sampled_aux,inter_univ] using And.intro near flag⟩

end DesignThresholds.Dependent
