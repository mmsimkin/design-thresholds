module

public import DesignThresholds.Shared.Extraction
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! Greedy repair of exceptional physical faces in the logarithmic bulk packing (§2).
An installation is indexed by the labelled pivot copy and its physical main block. -/
noncomputable section
open Classical
namespace DesignThresholds.Bulk
variable {F E C : Type*} [DecidableEq F] [DecidableEq E] [DecidableEq C]

/-- Radius-one relation on physical faces of the main/auxiliary union, with
the trivial step allowed so that radius two also covers shorter paths. -/
def Near (bd : E → Finset F) (S : Finset E) (e f : F) : Prop :=
  e=f ∨ ∃ t ∈ S, e ∈ bd t ∧ f ∈ bd t

def NearTwo (bd : E → Finset F) (S : Finset E) (e f : F) : Prop :=
  ∃ g, Near bd S e g ∧ Near bd S g f

/-- Other physical faces in the repair block for a pivot copy. -/
def sides (bd : E → Finset F) (face : C → F) (w : C × E) := (bd w.2).erase (face w.1)

/-- A partial repair assigns one main block to each processed labelled copy.
All sides avoid every exceptional root and all previously used sides. -/
structure Repair (bd : E → Finset F) (face : C → F) (bad : Finset F) (main : Finset E)
    (tasks : Finset C) (R : Finset (C × E)) : Prop where
  processed : R.image Prod.fst = tasks
  pivot_unique : Set.InjOn Prod.fst (R : Set (C × E))
  physical_unique : Set.InjOn Prod.snd (R : Set (C × E))
  blocks : ∀ w ∈ R, w.2 ∈ main ∧ face w.1 ∈ bd w.2
  good_sides : ∀ w ∈ R, Disjoint (sides bd face w) bad
  sides_disjoint : ∀ w ∈ R, ∀ v ∈ R, w ≠ v → Disjoint (sides bd face w) (sides bd face v)

omit [DecidableEq E] in
private theorem local_card {face : C → F} {R : Finset (C × E)} {tasks : Finset C}
    (processed : R.image Prod.fst = tasks) (unique : Set.InjOn Prod.fst (R : Set (C × E)))
    (localBad : Finset F) {lam : ℕ} (cap : ∀ f, (tasks.filter (fun x => face x = f)).card ≤ lam) :
    (R.filter (fun w => face w.1 ∈ localBad)).card ≤ localBad.card*lam := by
  classical
  let nearby := R.filter (fun w => face w.1 ∈ localBad)
  have code := Finset.card_le_card_of_injOn (s := nearby)
    (t := localBad.biUnion (fun f => tasks.filter (fun x => face x = f))) Prod.fst (by
      intro w hw
      obtain ⟨hw,hB⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_biUnion.mpr ⟨face w.1,hB,Finset.mem_filter.mpr
        ⟨processed ▸ Finset.mem_image_of_mem Prod.fst hw,rfl⟩⟩)
    (fun _ h _ h' => unique (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h').1)
  exact code.trans (Finset.card_biUnion_le_card_mul _ _ _ (fun f _ => cap f))

omit [DecidableEq E] in
/-- All repair blocks contributing a side adjacent to e have pivots in its
radius-two exception set. Consequently there are at most k·λ·d locally
relevant side faces, for every prefix (and also after every repair). -/
theorem repair_near_sides {bd : E → Finset F} {face : C → F} {bad : Finset F}
    {main S : Finset E} {tasks : Finset C} {R : Finset (C × E)} (repair : Repair bd face bad main tasks R)
    (sample : main ⊆ S) (roots : ∀ x ∈ tasks, face x ∈ bad) {d lam k : ℕ}
    (width : ∀ t ∈ main, (bd t).card ≤ d) (cap : ∀ f, (tasks.filter (fun x => face x = f)).card ≤ lam)
    (e : F) (ball : (bad.filter (fun f => NearTwo bd S e f)).card ≤ k) :
    ((R.biUnion (sides bd face)).filter (fun g => Near bd S e g)).card ≤ k*lam*d := by
  classical
  let localBad := bad.filter (fun f => NearTwo bd S e f)
  let nearby := R.filter (fun w => face w.1 ∈ localBad)
  have sub : (R.biUnion (sides bd face)).filter (fun g => Near bd S e g) ⊆ nearby.biUnion (sides bd face) := by
    intro g hg
    obtain ⟨hg,close⟩ := Finset.mem_filter.mp hg
    obtain ⟨w,hw,side⟩ := Finset.mem_biUnion.mp hg
    obtain ⟨mainw,pivot⟩ := repair.blocks w hw
    have hb := roots _ (repair.processed ▸ Finset.mem_image_of_mem Prod.fst hw)
    exact Finset.mem_biUnion.mpr ⟨w,Finset.mem_filter.mpr ⟨hw,Finset.mem_filter.mpr
      ⟨hb,g,close,Or.inr ⟨w.2,sample mainw,(Finset.mem_erase.mp side).2,pivot⟩⟩⟩,side⟩
  apply (Finset.card_le_card sub).trans
  apply (Finset.card_biUnion_le_card_mul _ _ d (fun w hw =>
    (Finset.card_le_card (Finset.erase_subset ..)).trans (width _ (repair.blocks w (Finset.mem_filter.mp hw).1).1))).trans
  exact Nat.mul_le_mul_right _ ((local_card repair.processed repair.pivot_unique localBad cap).trans (Nat.mul_le_mul_right _ ball))

/-- Finite greedy repair on the actual main block pool. Every root has more
than b(k+kλd) choices, where b bounds pair codegrees. At least two faces per
block ensure that even repeated copies of the same pivot use distinct blocks. -/
theorem exists_repair (bd : E → Finset F) (face : C → F) (S main : Finset E) (sample : main ⊆ S)
    (bad : Finset F) (tasks : Finset C) (roots : ∀ x ∈ tasks, face x ∈ bad) {b k lam d : ℕ}
    (cap : ∀ e, (tasks.filter (fun x => face x = e)).card ≤ lam)
    (width : ∀ t ∈ main, 2 ≤ (bd t).card ∧ (bd t).card ≤ d)
    (ball : ∀ e, (bad.filter (fun f => NearTwo bd S e f)).card ≤ k)
    (codeg : ∀ e f, e ≠ f → (main.filter (fun t => e ∈ bd t ∧ f ∈ bd t)).card ≤ b)
    (available : ∀ x ∈ tasks, (k+k*lam*d)*b < (main.filter (fun t => face x ∈ bd t)).card) :
    ∃ R : Finset (C × E), Repair bd face bad main tasks R := by
  classical
  induction tasks using Finset.induction_on with
  | empty => exact ⟨∅,by constructor <;> simp⟩
  | @insert x tasks hx ih =>
    have mem : ∀ y ∈ tasks, y ∈ insert x tasks := fun _ => Finset.mem_insert_of_mem
    have smallcap (e) : (tasks.filter (fun y => face y = e)).card ≤ lam := by
      apply (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert x tasks))).trans (cap e)
    obtain ⟨R,rec⟩ := ih (fun _ h => roots _ (mem _ h)) smallcap (fun _ h => available _ (mem _ h))
    let e := face x
    let localBad := bad.filter (fun f => NearTwo bd S e f)
    let used := (R.biUnion (sides bd face)).filter (fun g => Near bd S e g)
    let obstacles := (localBad ∪ used).erase e
    let hit (f : F) := main.filter (fun t => e ∈ bd t ∧ f ∈ bd t)
    have nused := repair_near_sides rec sample (fun _ h => roots _ (mem _ h)) (fun t ht => (width t ht).2) smallcap e (ball e)
    have ob : obstacles.card ≤ k+k*lam*d := (Finset.card_le_card (Finset.erase_subset ..)).trans
      ((Finset.card_union_le ..).trans (Nat.add_le_add (ball e) nused))
    have forbidden := Finset.card_biUnion_le_card_mul obstacles hit b (fun f hf => codeg e f (Finset.mem_erase.mp hf).1.symm)
    have opts := available x (Finset.mem_insert_self ..)
    obtain ⟨t,hmain,havoid⟩ := Finset.not_subset.mp (show ¬ main.filter (fun t => e ∈ bd t) ⊆ obstacles.biUnion hit by
      intro sub
      exact opts.not_ge ((Finset.card_le_card sub).trans (forbidden.trans (Nat.mul_le_mul_right _ ob))))
    obtain ⟨ht,et⟩ := Finset.mem_filter.mp hmain
    let w := (x,t)
    have adjacent (g) (hg : g ∈ sides bd face w) : Near bd S e g :=
      Or.inr ⟨t,sample ht,et,(Finset.mem_erase.mp hg).2⟩
    have avoid (g) (hg : g ∈ sides bd face w) : g ∉ localBad ∪ used := fun h =>
      havoid (Finset.mem_biUnion.mpr ⟨g,Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hg).1,h⟩,
        Finset.mem_filter.mpr ⟨ht,et,(Finset.mem_erase.mp hg).2⟩⟩)
    have sidegood : Disjoint (sides bd face w) bad := Finset.disjoint_left.mpr fun g hg hbad =>
      avoid g hg (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hbad,g,adjacent g hg,Or.inl rfl⟩))
    have disj (v) (hv : v ∈ R) : Disjoint (sides bd face w) (sides bd face v) :=
      Finset.disjoint_left.mpr fun g hg hv' => avoid g hg (Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨v,hv,hv'⟩,adjacent g hg⟩))
    have newx (v) (hv : v ∈ R) : x ≠ v.1 := fun he => hx (he ▸ rec.processed ▸ Finset.mem_image_of_mem Prod.fst hv)
    have newt (v) (hv : v ∈ R) : t ≠ v.2 := by
      intro eq
      have pivot := eq ▸ (rec.blocks v hv).2
      have eqface : face v.1 = e := by
        by_contra ne
        exact Finset.disjoint_left.mp sidegood (Finset.mem_erase.mpr ⟨ne,pivot⟩)
          (roots _ (mem _ (rec.processed ▸ Finset.mem_image_of_mem Prod.fst hv)))
      have hn : (sides bd face w).Nonempty := by
        apply Finset.card_pos.mp
        change 0 < ((bd t).erase e).card
        rw [Finset.card_erase_of_mem et]
        have := (width t ht).1
        omega
      obtain ⟨g,hg⟩ := hn
      have same : sides bd face v = sides bd face w := by simp only [sides,w,← eq,eqface,e]
      exact Finset.disjoint_left.mp (disj v hv) hg (same.symm ▸ hg)
    refine ⟨insert w R,?_⟩
    constructor
    · simp [w,rec.processed]
    · intro a ha v hv eq
      rcases Finset.mem_insert.mp ha with rfl | ha <;> rcases Finset.mem_insert.mp hv with rfl | hv
      · rfl
      · exact False.elim (newx _ hv eq)
      · exact False.elim (newx _ ha eq.symm)
      · exact rec.pivot_unique ha hv eq
    · intro a ha v hv eq
      rcases Finset.mem_insert.mp ha with rfl | ha <;> rcases Finset.mem_insert.mp hv with rfl | hv
      · rfl
      · exact False.elim (newt _ hv eq)
      · exact False.elim (newt _ ha eq.symm)
      · exact rec.physical_unique ha hv eq
    · intro v hv; rcases Finset.mem_insert.mp hv with rfl | h
      · exact ⟨ht,et⟩
      · exact rec.blocks v h
    · intro v hv; rcases Finset.mem_insert.mp hv with rfl | h
      · exact sidegood
      · exact rec.good_sides v h
    · intro a ha v hv ne
      rcases Finset.mem_insert.mp ha with rfl | ha <;> rcases Finset.mem_insert.mp hv with rfl | hv
      · contradiction
      · exact disj _ hv
      · exact (disj _ ha).symm
      · exact rec.sides_disjoint _ ha _ hv ne

end DesignThresholds.Bulk
