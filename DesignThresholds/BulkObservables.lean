module

public import DesignThresholds.BulkRealization

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Identification of the degree, star and codegree observables from one
categorical draw with the deterministic repair tests. -/
noncomputable section
open Classical Finset
namespace DesignThresholds.Bulk.Draw
variable {F C E : Type*} [DecidableEq F] [DecidableEq C]

def unionTest {A : Type*} [Fintype A] : Finset (Outcome A) := univ.filter (fun o => o.1=true ∨ o.2.isSome=true)
def availableTest {A : Type*} [Fintype A] (p : Prop) : Finset (Outcome A) := univ.filter (fun o => p ∧ o.1=true ∧ o.2.isSome=false)

def ordLabels {B : Finset F} {cp : F → Finset C} {face : C → F} {Y : Finset F}
    (v : F → C) (o : Outcome (Action B cp face Y)) := if suppliesOrd o then labels v o else ∅

def resLabels {B : Finset F} {cp : F → Finset C} {face : C → F} {Y : Finset F}
    (v : F → C) (o : Outcome (Action B cp face Y)) := if suppliesRes o then labels v o else ∅

variable [Fintype E] [DecidableEq E]

theorem sampled_union {A : E → Type*} [∀ i,Fintype (A i)] (x : ∀ i,Outcome (A i)) :
    Product.sampled (fun i => unionTest (A := A i)) x = ActionWeights.mainSample x ∪ ActionWeights.auxSample x := by
  ext i; simp [Product.sampled,unionTest,ActionWeights.mainSample,ActionWeights.auxSample]

theorem sampled_available {A : E → Type*} [∀ i,Fintype (A i)] (x : ∀ i,Outcome (A i))
    (bd : E → Finset F) (eligible : E → Prop) (f : F) :
    Product.sampled (fun i => availableTest (A := A i) (eligible i ∧ f∈bd i)) x =
      hits bd (repairSample x eligible) f := by
  ext i
  simp [Product.sampled,availableTest,hits,repairSample,ActionWeights.mainSample,ActionWeights.auxSample,and_assoc,and_comm,and_left_comm]

theorem sampled_codegree {A : E → Type*} [∀ i,Fintype (A i)] (x : ∀ i,Outcome (A i))
    (bd : E → Finset F) (f g : F) :
    Product.sampled (fun i => if f∈bd i ∧ g∈bd i then unionTest (A := A i) else ∅) x =
      (ActionWeights.mainSample x ∪ ActionWeights.auxSample x).filter (fun i => f∈bd i ∧ g∈bd i) := by
  ext i
  by_cases h : f∈bd i ∧ g∈bd i <;> simp [Product.sampled,unionTest,ActionWeights.mainSample,ActionWeights.auxSample,h]

omit [DecidableEq E] in
private theorem degree_from_filter {Ω : E → Type*} (edge : ∀ i, Ω i → Finset C)
    (c : C) (x : ∀ i,Ω i) (P : ∀ i, Ω i → Prop) :
    Product.degree (fun i o => if P i o then edge i o else ∅) c x =
      ((univ.filter (fun i => P i (x i) ∧ c ∈ edge i (x i))).card:ℝ) := by
  unfold Product.degree
  rw [sum_boole]
  congr 2
  ext i
  by_cases h : P i (x i) <;> simp [h]

omit [DecidableEq E] in
theorem ord_degree {bd : E → Finset F} {cp : F → Finset C} {face : C → F} {Y : Finset F}
    (v : F → C) (x : ∀ i,Outcome (Action (bd i) cp face Y)) (c : C) :
    Product.degree (fun _ o => ordLabels v o) c x = ((hits (fun i => labels v (x i)) (ordinarySample x) c).card:ℝ) := by
  unfold ordLabels
  rw [degree_from_filter]
  simp [hits,ordinarySample,filter_filter]

omit [DecidableEq E] in
theorem res_degree {bd : E → Finset F} {cp : F → Finset C} {face : C → F} {Y : Finset F}
    (v : F → C) (x : ∀ i,Outcome (Action (bd i) cp face Y)) (c : C) :
    Product.degree (fun _ o => resLabels v o) c x = ((hits (fun i => labels v (x i)) (reserveSample x) c).card:ℝ) := by
  unfold resLabels
  rw [degree_from_filter]
  simp [hits,reserveSample,filter_filter]

omit [DecidableEq E] in
theorem degreeMean_eq_countMean {Ω : E → Type*} [∀ i,Fintype (Ω i)] (L : Product.Law Ω)
    (edge : ∀ i, Ω i → Finset C) (c : C) :
    Product.degreeMean L edge c = Product.countMean L (fun i => univ.filter (fun o => c ∈ edge i o)) := by
  classical
  simp [Product.degreeMean,Product.countMean,Product.mean,Finset.sum_filter,mul_ite]

omit [DecidableEq E] [Fintype E] in
theorem ordinary_label_test (bd : E → Finset F) (cp : F → Finset C) (face : C → F) (Y : Finset F) (v : F → C) (c : C) (i : E) :
    univ.filter (fun o : Outcome (Action (bd i) cp face Y) => c∈ordLabels v o) = test (fun j => ordHits (bd j) cp face Y c) i := by
  ext o
  rcases o with ⟨b,(_ | (_ | (w | p)))⟩ <;> simp [ordLabels,suppliesOrd,labels,test,ordHits]
  exact ⟨fun h => ⟨w.val,w.property,h,rfl⟩,fun ⟨_,_,h,eq⟩ => eq ▸ h⟩

omit [DecidableEq E] [Fintype E] in
theorem reserve_label_test (bd : E → Finset F) (U : Finset C) (face : C → F) (Y : Finset F)
    (v : F → C) (disj : Disjoint U (Y.image v)) (c : C) (i : E) :
    (c ∈ U → univ.filter (fun o : Outcome (Action (bd i) (fiber U face) face Y) => c∈resLabels v o) =
      test (fun j => resPivots (bd j) (fiber U face) face Y c) i) ∧
    (c ∈ Y.image v → univ.filter (fun o : Outcome (Action (bd i) (fiber U face) face Y) => c∈resLabels v o) =
      test (fun j => resSides (bd j) (fiber U face) face Y v c) i) := by
  have side (p : pivots (bd i) (fiber U face) face Y) : ((bd i).erase (face p.val)).image v ⊆ Y.image v :=
    image_subset_image (mem_filter.mp p.property).2
  have pivot (p : pivots (bd i) (fiber U face) face Y) : p.val∈U := by
    obtain ⟨_,_,h⟩ := mem_biUnion.mp (mem_filter.mp p.property).1
    exact (mem_filter.mp h).1
  constructor
  · intro cu; ext o
    rcases o with ⟨b,(_ | (_ | (w | p)))⟩ <;> simp [resLabels,suppliesRes,labels,test,resPivots,reserveEdge]
    have miss : c∉((bd i).erase (face p.val)).image v := fun h => disjoint_left.mp disj cu (side p h)
    simp [eq_comm]
    intro j jne hj eq
    exact (miss (mem_image.mpr ⟨j,mem_erase.mpr ⟨jne,hj⟩,eq.symm⟩)).elim
  · intro cv; ext o
    rcases o with ⟨b,(_ | (_ | (w | p)))⟩ <;> simp [resLabels,suppliesRes,labels,test,resSides,reserveEdge]
    have ne : c≠p.val := fun h => disjoint_left.mp disj (h ▸ pivot p) cv
    simp [ne]


omit [DecidableEq E] [Fintype E] in
theorem union_mass {A : E → Type*} [∀ i,Fintype (A i)] (W : ActionWeights A) (i : E) :
    ∑ o ∈ unionTest (A := A i), W.law.p i o = W.main i+W.aux i-W.main i*W.aux i := by
  classical
  rw [unionTest,Finset.sum_filter,Fintype.sum_prod_type,Fintype.sum_bool]
  simp [Fintype.sum_option,ActionWeights.law,ActionWeights.auxMass,ActionWeights.bitMass,← Finset.mul_sum]
  ring

omit [DecidableEq E] in
theorem physical_star_mean {A : E → Type*} [∀ i,Fintype (A i)] (W : ActionWeights A)
    (bd : E → Finset F) (f : F) {p : ℝ} (cap : ∀ i,W.main i+W.aux i ≤ p) :
    (∑ i ∈ Product.star bd f, ∑ o ∈ unionTest (A := A i),W.law.p i o) ≤ (Product.star bd f).card*p := by
  simp_rw [union_mass]
  apply (Finset.sum_le_sum (g := fun _ => p) (fun i _ => (sub_le_self _ (mul_nonneg (W.main_mem i).1 (W.aux_mem i).1)).trans (cap i))).trans_eq
  simp

omit [DecidableEq E] in
theorem physical_pair_mean {A : E → Type*} [∀ i,Fintype (A i)] (W : ActionWeights A)
    (bd : E → Finset F) (f g : F) {p : ℝ} (cap : ∀ i,W.main i+W.aux i ≤ p) :
    Product.countMean W.law (fun i => if f∈bd i ∧ g∈bd i then unionTest (A := A i) else ∅) ≤
      (Finset.univ.filter (fun i => f∈bd i ∧ g∈bd i)).card*p := by
  classical
  unfold Product.countMean
  apply (Finset.sum_le_sum (g := fun i => if f∈bd i ∧ g∈bd i then p else 0) ?_).trans_eq
  · rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  intro i _
  by_cases h : f∈bd i ∧ g∈bd i
  · simp only [ite_eq_left h,union_mass]
    exact (sub_le_self _ (mul_nonneg (W.main_mem i).1 (W.aux_mem i).1)).trans (cap i)
  · simp [h]

end DesignThresholds.Bulk.Draw
