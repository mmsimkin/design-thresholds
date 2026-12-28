module

public import DesignThresholds.BulkActions
public import DesignThresholds.BulkPacking

@[expose] public section

/-! The deterministic geometry of one actual §2 draw, including present
unused auxiliary blocks, distinct categorical alternatives and labelled copies. -/
noncomputable section
open Classical Finset
namespace DesignThresholds.Bulk.Draw
variable {F C E : Type*} [DecidableEq F] [DecidableEq C]

def fiber (U : Finset C) (face : C → F) (f : F) := U.filter (fun c => face c=f)

private theorem word_geometry (B : Finset F) (U : Finset C) (face : C → F)
    (w : words B (fiber U face)) :
    ordinaryEdge w ⊆ U ∧ (ordinaryEdge w).image face=B ∧ Set.InjOn face (ordinaryEdge w : Set C) := by
  have fy (f : B) := mem_filter.mp (Fintype.mem_piFinset.mp w.property f)
  refine ⟨?_,?_,?_⟩
  · intro c hc
    obtain ⟨f,_,rfl⟩ := mem_image.mp hc
    exact (fy f).1
  · ext f
    constructor
    · intro h
      obtain ⟨c,hc,rfl⟩ := mem_image.mp h
      obtain ⟨j,_,rfl⟩ := mem_image.mp hc
      rw [(fy j).2]; exact j.property
    · intro h
      let j : B := ⟨f,h⟩
      exact mem_image.mpr ⟨w.val j,mem_image_of_mem w.val (mem_univ j),(fy j).2⟩
  · intro a ha b hb eq
    obtain ⟨f,_,rfl⟩ := mem_image.mp ha
    obtain ⟨g,_,rfl⟩ := mem_image.mp hb
    exact congrArg w.val (Subtype.ext ((fy f).2.symm.trans (eq.trans (fy g).2)))

private theorem pivot_geometry (B : Finset F) (U : Finset C) (face : C → F) (Y : Finset F)
    (v : F → C) (base : ∀ f,face (v f)=f) (disj : Disjoint U (Y.image v))
    (c : pivots B (fiber U face) face Y) :
    reserveEdge v c ⊆ U ∪ Y.image v ∧ ((reserveEdge v c)∩U).card=1 ∧
    (reserveEdge v c).image face=B ∧ Set.InjOn face (reserveEdge v c : Set C) := by
  obtain ⟨mem,side⟩ := mem_filter.mp c.property
  obtain ⟨f,hf,cf⟩ := mem_biUnion.mp mem
  obtain ⟨cu,fc⟩ := mem_filter.mp cf
  have root : face c.val∈B := fc ▸ hf
  let S := (B.erase (face c.val)).image v
  have sv : S⊆Y.image v := image_subset_image side
  have verts (j) (hj : j∈S) : j=v (face j) ∧ face j∈B.erase (face c.val) := by
    obtain ⟨f,h,rfl⟩ := mem_image.mp hj
    rw [base]; exact ⟨rfl,h⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro u hu
    rcases mem_insert.mp hu with rfl | h
    · exact mem_union_left _ cu
    · exact mem_union_right _ (sv h)
  · have eq : reserveEdge v c ∩ U={c.val} := by
      ext a
      simp only [mem_inter,mem_singleton]
      constructor
      · rintro ⟨edge,au⟩
        exact (mem_insert.mp edge).resolve_right (fun h => disjoint_left.mp disj au (sv h))
      · rintro rfl; exact ⟨mem_insert_self ..,cu⟩
    rw [eq,card_singleton]
  · simp [reserveEdge,image_image,Function.comp_def,base,Finset.insert_erase root]
  · intro a ha b hb eq
    rcases mem_insert.mp ha with a' | a' <;> rcases mem_insert.mp hb with b' | b'
    · exact a'.trans b'.symm
    · exact ((mem_erase.mp (verts b b').2).1 ((congrArg face a').symm.trans eq).symm).elim
    · exact ((mem_erase.mp (verts a a').2).1 (eq.trans (congrArg face b'))).elim
    · exact (verts a a').1.trans ((congrArg v eq).trans (verts b b').1.symm)

def suppliesOrd {B : Finset F} {cp : F → Finset C} {face : C → F} {Y : Finset F}
    (o : Outcome (Action B cp face Y)) : Prop := ∃ w, o.2=some (some (.inl w))

def suppliesRes {B : Finset F} {cp : F → Finset C} {face : C → F} {Y : Finset F}
    (o : Outcome (Action B cp face Y)) : Prop := ∃ c, o.2=some (some (.inr c))

def labels {B : Finset F} {cp : F → Finset C} {face : C → F} {Y : Finset F}
    (v : F → C) (o : Outcome (Action B cp face Y)) : Finset C :=
  match o.2 with
  | some (some (.inl w)) => ordinaryEdge w
  | some (some (.inr c)) => reserveEdge v c
  | _ => ∅

variable [Fintype E] [DecidableEq E]

def ordinarySample {bd : E → Finset F} {cp : F → Finset C} {face : C → F} {Y : Finset F}
    (x : ∀ i,Outcome (Action (bd i) cp face Y)) := Finset.univ.filter (fun i => suppliesOrd (x i))

def reserveSample {bd : E → Finset F} {cp : F → Finset C} {face : C → F} {Y : Finset F}
    (x : ∀ i,Outcome (Action (bd i) cp face Y)) := Finset.univ.filter (fun i => suppliesRes (x i))

def repairSample {A : E → Type*} (x : ∀ i,Outcome (A i)) (eligible : E → Prop) :=
  (ActionWeights.mainSample x \ ActionWeights.auxSample x).filter eligible

/-- Assemble all fields of Ready on a single realization from the six
numerical tests. Copy geometry, eligibility and categorical disjointness
are consequences of the actual physical outcomes. -/
theorem ready_of_tests (bd : E → Finset F) (U : Finset C) (face : C → F) (Y : Finset F)
    (v pick : F → C) (vBase : ∀ f,face (v f)=f) (pickBase : ∀ f,face (pick f)=f)
    (disj : Disjoint U (Y.image v)) (eligible : E → Prop)
    (pos : ∀ i, eligible i → ∀ f ∈ bd i,pick f∈U)
    (x : ∀ i,Outcome (Action (bd i) (fiber U face) face Y)) (bad : Finset F)
    {d b k lam : ℕ} {D ξ : ℝ} (width : ∀ i,(bd i).card=d) (mult : ∀ f,(fiber U face f).card≤lam)
    (balls : ∀ f,(bad.filter (fun g => NearTwo bd (ActionWeights.mainSample x ∪ ActionWeights.auxSample x) f g)).card ≤ k)
    (cd : ∀ e f, e≠f → ((ActionWeights.mainSample x ∪ ActionWeights.auxSample x).filter
      (fun i => e∈bd i ∧ f∈bd i)).card ≤ b)
    (av : ∀ c ∈ repairTasks U face bad,(k+k*lam*d)*b < (hits bd (repairSample x eligible) (face c)).card)
    (repair : ((k+k*lam*d)*b:ℕ) ≤ D^(3/4:ℝ)/4) (codeg : (b:ℝ) ≤ D^(3/4:ℝ))
    (regular : ∀ c ∈ U,face c ∉ bad → D-3*D^(3/4:ℝ)/4 ≤ (hits (fun i => labels v (x i)) (ordinarySample x) c).card ∧
      ((hits (fun i => labels v (x i)) (ordinarySample x) c).card:ℝ) ≤ D ∧ D^(1-ξ) ≤ (hits (fun i => labels v (x i)) (reserveSample x) c).card)
    (res : ∀ c ∈ Y.image v,((hits (fun i => labels v (x i)) (reserveSample x) c).card:ℝ) ≤ D) :
    Ready bd face pick (fun i => labels v (x i)) U (Y.image v) bad (ActionWeights.mainSample x ∪ ActionWeights.auxSample x)
      (repairSample x eligible) (ordinarySample x) (reserveSample x) d b k lam D ξ := by
  classical
  have inj : Set.InjOn face (Y.image v : Set C) := by
    intro a ha b hb eq
    obtain ⟨f,_,rfl⟩ := mem_image.mp ha
    obtain ⟨g,_,rfl⟩ := mem_image.mp hb
    exact congrArg v ((vBase f).symm.trans (eq.trans (vBase g)))
  have geom (i) (h : i∈ordinarySample x ∪ reserveSample x) :
      (labels v (x i)).image face=bd i ∧ Set.InjOn face (labels v (x i) : Set C) := by
    rcases mem_union.mp h with ord | rr
    · obtain ⟨w,hw⟩ := (mem_filter.mp ord).2
      simpa [labels,hw] using (word_geometry (bd i) U face w).2
    · obtain ⟨c,hc⟩ := (mem_filter.mp rr).2
      simpa [labels,hc] using (pivot_geometry (bd i) U face Y v vBase disj c).2.2
  have sub : ordinarySample x ∪ reserveSample x ⊆ ActionWeights.auxSample x := by
    intro i hi
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hi with a | b
    · obtain ⟨_,h⟩ := (mem_filter.mp a).2; simp [h]
    · obtain ⟨_,h⟩ := (mem_filter.mp b).2; simp [h]
  refine ⟨disj,inj,pickBase,(fun i hi => pos i (mem_filter.mp hi).2),
    (filter_subset ..).trans (sdiff_subset.trans subset_union_left),sub.trans subset_union_right,?_,?_,fun i _ => width i,?_,
    fun i hi => (geom i hi).1,fun i hi => (geom i hi).2,?_,?_,mult,balls,cd,av,repair,codeg,regular,res⟩
  · exact disjoint_left.mpr (fun i hi hu => (mem_sdiff.mp (mem_filter.mp hi).1).2 (sub hu))
  · apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨w,a⟩ := (mem_filter.mp hi).2
    obtain ⟨c,b⟩ := (mem_filter.mp hj).2
    simp [a] at b
  · intro i hi
    exact (card_image_of_injOn (geom i hi).2).symm.trans ((congrArg card (geom i hi).1).trans (width i))
  · intro i hi
    obtain ⟨w,h⟩ := (mem_filter.mp hi).2
    simpa [labels,h] using (word_geometry (bd i) U face w).1
  · intro i hi
    obtain ⟨c,h⟩ := (mem_filter.mp hi).2
    have g := pivot_geometry (bd i) U face Y v vBase disj c
    simpa [labels,h] using And.intro g.1 g.2.1

end DesignThresholds.Bulk.Draw
