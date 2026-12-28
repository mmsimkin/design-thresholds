module

public import DesignThresholds.BulkRepair
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-! Lifting the physical repair to labelled copies and bounding the effect on
the categorical auxiliary edges, in §2. -/
noncomputable section
open Classical
namespace DesignThresholds.Bulk
open Shared
variable {F E C : Type*} [DecidableEq F] [DecidableEq E] [DecidableEq C]

/-- The pivot keeps its own labelled copy; a nonexceptional side receives
one fixed copy of that side, possible because no side is used twice. -/
def repairEdge (bd : E → Finset F) (face : C → F) (pick : F → C) (w : C × E) :=
  insert w.1 ((sides bd face w).image pick)

omit [DecidableEq E] in
theorem repair_labels {bd : E → Finset F} {face : C → F} {bad : Finset F} {main : Finset E}
    {tasks : Finset C} {R : Finset (C × E)} (rec : Repair bd face bad main tasks R)
    (U : Finset C) (pick : F → C) (base : ∀ f, face (pick f) = f)
    (allowed : ∀ t ∈ main, ∀ f ∈ bd t, pick f ∈ U) (tasksub : tasks ⊆ U)
    (badtask : ∀ x ∈ tasks, face x ∈ bad) :
    Matching (repairEdge bd face pick) R ∧ tasks ⊆ covered (repairEdge bd face pick) R ∧
    covered (repairEdge bd face pick) R ⊆ U ∧
    ∀ w ∈ R, (repairEdge bd face pick w).image face = bd w.2 ∧
      Set.InjOn face (repairEdge bd face pick w : Set C) := by
  classical
  have root (w) (hw : w ∈ R) := rec.processed ▸ Finset.mem_image_of_mem Prod.fst hw
  have image_side (w : C × E) : ((sides bd face w).image pick).image face = sides bd face w := by
    simp [Finset.image_image,Function.comp_def,base]
  refine ⟨?_,?_,?_,?_⟩
  · intro a ha b hb x xa xb
    rcases Finset.mem_insert.mp xa with eq | side <;> rcases Finset.mem_insert.mp xb with eq' | side'
    · exact rec.pivot_unique ha hb (eq.symm.trans eq')
    · obtain ⟨f,hf,ef⟩ := Finset.mem_image.mp side'
      exact False.elim (Finset.disjoint_left.mp (rec.good_sides b hb) hf
        ((base f) ▸ (ef.trans eq).symm ▸ badtask _ (root a ha)))
    · obtain ⟨f,hf,ef⟩ := Finset.mem_image.mp side
      exact False.elim (Finset.disjoint_left.mp (rec.good_sides a ha) hf
        ((base f) ▸ (ef.trans eq').symm ▸ badtask _ (root b hb)))
    · obtain ⟨f,hf,eq⟩ := Finset.mem_image.mp side
      obtain ⟨g,hg,eq'⟩ := Finset.mem_image.mp side'
      have fg : f = g := (base f).symm.trans ((congrArg face (eq.trans eq'.symm)).trans (base g))
      by_contra ne
      exact Finset.disjoint_left.mp (rec.sides_disjoint a ha b hb ne) hf (fg.symm ▸ hg)
  · intro x hx
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp (rec.processed.symm ▸ hx)
    exact Finset.mem_biUnion.mpr ⟨w,hw,Finset.mem_insert_self ..⟩
  · intro x hx
    obtain ⟨w,hw,hx⟩ := Finset.mem_biUnion.mp hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact tasksub (root w hw)
    · obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hx
      exact allowed w.2 (rec.blocks w hw).1 f (Finset.mem_erase.mp hf).2
  · intro w hw
    constructor
    · rw [repairEdge,Finset.image_insert,image_side,sides,Finset.insert_erase (rec.blocks w hw).2]
    · intro a ha b hb eq
      rcases Finset.mem_insert.mp ha with rfl | ha <;> rcases Finset.mem_insert.mp hb with rfl | hb
      · rfl
      · obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hb
        exact False.elim ((Finset.mem_erase.mp hf).1 ((base f).symm.trans eq.symm))
      · obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp ha
        exact False.elim ((Finset.mem_erase.mp hf).1 ((base f).symm.trans eq))
      · obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hb
        exact congrArg pick ((base f).symm.trans (eq.trans (base g)))

/-- Delete labelled edges touching a used ordinary copy. -/
def remaining (edge : E → Finset C) (family : Finset E) (used : Finset C) :=
  family.filter (fun t => Disjoint (edge t) used)

def hits (edge : E → Finset C) (family : Finset E) (x : C) := family.filter (fun t => x ∈ edge t)

def pairs (edge : E → Finset C) (family : Finset E) (x y : C) := family.filter (fun t => x ∈ edge t ∧ y ∈ edge t)

omit [DecidableEq E] in
/-- A reserve edge at a surviving pivot retains its degree because that pivot
is its only ordinary labelled copy. -/
theorem remaining_reserve {edge : E → Finset C} {family : Finset E} {U used : Finset C}
    (usedsub : used ⊆ U) (one : ∀ t ∈ family, ((edge t) ∩ U).card = 1) {x : C}
    (hx : x ∈ U \ used) : hits edge (remaining edge family used) x = hits edge family x := by
  ext t
  constructor
  · intro ht
    obtain ⟨ht,hx⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,hx⟩
  · intro ht
    obtain ⟨ht,xt⟩ := Finset.mem_filter.mp ht
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_filter.mpr ⟨ht,Finset.disjoint_left.mpr (fun y yt yused => ?_)⟩,xt⟩
    obtain ⟨v,eq⟩ := Finset.card_eq_one.mp (one t ht)
    have xeq : x = v := Finset.mem_singleton.mp (eq ▸ Finset.mem_inter.mpr ⟨xt,(Finset.mem_sdiff.mp hx).1⟩)
    have yeq : y = v := Finset.mem_singleton.mp (eq ▸ Finset.mem_inter.mpr ⟨yt,usedsub yused⟩)
    exact (Finset.mem_sdiff.mp hx).2 ((yeq.trans xeq.symm) ▸ yused)

/-- Quantitative degree transfer for an ordinary auxiliary edge at a surviving
copy. The sampled union S witnesses both paths in the radius-two ball. -/
theorem remaining_ordinary {bd : E → Finset F} {face : C → F} {bad : Finset F} {main S ord : Finset E}
    {tasks : Finset C} {R : Finset (C × E)} (repair : Repair bd face bad main tasks R)
    (sample : main ⊆ S) (osample : ord ⊆ S) (badtask : ∀ x ∈ tasks, face x ∈ bad)
    (pick : F → C) (base : ∀ f, face (pick f) = f) {b k d lam : ℕ}
    (width : ∀ t ∈ main, (bd t).card ≤ d) (cap : ∀ e, (tasks.filter (fun y => face y=e)).card ≤ lam)
    (ball : ∀ e, (bad.filter (fun f => NearTwo bd S e f)).card ≤ k)
    (edge : E → Finset C) (physical : ∀ t ∈ ord, (edge t).image face = bd t)
    (inj : ∀ t ∈ ord, Set.InjOn face (edge t : Set C))
    (codeg : ∀ e f, e ≠ f → (ord.filter (fun t => e ∈ bd t ∧ f ∈ bd t)).card ≤ b)
    (x : C) (alive : x ∉ covered (repairEdge bd face pick) R) :
    let used := covered (repairEdge bd face pick) R
    (hits edge ord x).card ≤ (hits edge (remaining edge ord used) x).card + (k+k*lam*d)*b := by
  classical
  let used := covered (repairEdge bd face pick) R
  let e := face x
  let localBad := bad.filter (fun f => NearTwo bd S e f)
  let usedSides := (R.biUnion (sides bd face)).filter (fun g => Near bd S e g)
  let obstacles := (localBad ∪ usedSides).erase e
  let blocked (f : F) := ord.filter (fun t => e ∈ bd t ∧ f ∈ bd t)
  have nused := repair_near_sides repair sample badtask width cap e (ball e)
  have ob : obstacles.card ≤ k+k*lam*d := (Finset.card_le_card (Finset.erase_subset ..)).trans
    ((Finset.card_union_le ..).trans (Nat.add_le_add (ball e) nused))
  have coverage : hits edge ord x ⊆ hits edge (remaining edge ord used) x ∪ obstacles.biUnion blocked := by
    intro t ht
    obtain ⟨ht,xt⟩ := Finset.mem_filter.mp ht
    by_cases free : Disjoint (edge t) used
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ht,free⟩,xt⟩)
    obtain ⟨y,yt,yused⟩ := Finset.not_disjoint_iff.mp free
    have xyt : e ≠ face y := fun eq => alive ((inj t ht xt yt eq).symm ▸ yused)
    have xe : e ∈ bd t := physical t ht ▸ Finset.mem_image_of_mem face xt
    have ye : face y ∈ bd t := physical t ht ▸ Finset.mem_image_of_mem face yt
    have adj : Near bd S e (face y) := Or.inr ⟨t,osample ht,xe,ye⟩
    obtain ⟨w,hw,mem⟩ := Finset.mem_biUnion.mp yused
    have obmem : face y ∈ localBad ∪ usedSides := by
      rcases Finset.mem_insert.mp mem with eq | side
      · rw [eq] at adj ⊢
        have h := badtask w.1 (repair.processed ▸ Finset.mem_image_of_mem Prod.fst hw)
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,_,adj,Or.inl rfl⟩)
      · obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp side
        rw [base] at adj ⊢
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨w,hw,hf⟩,adj⟩)
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨face y,Finset.mem_erase.mpr ⟨xyt.symm,obmem⟩,
      Finset.mem_filter.mpr ⟨ht,xe,ye⟩⟩)
  apply (Finset.card_le_card coverage).trans ((Finset.card_union_le ..).trans (Nat.add_le_add_left _ _))
  exact (Finset.card_biUnion_le_card_mul obstacles blocked _ (fun f hf => codeg e f (Finset.mem_erase.mp hf).1.symm)).trans
    (Nat.mul_le_mul_right _ ob)

end DesignThresholds.Bulk
