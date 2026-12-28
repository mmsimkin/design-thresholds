module

public import DesignThresholds.PhysicalAtoms
public import DesignThresholds.ListSiteBounds

@[expose] public section

/-! Combine signed copies with the actual singleton guest copies. -/
noncomputable section
namespace DesignThresholds.PartiteList.Choices
open Finset PartiteLift Template.Copies
open scoped Classical
set_option autoImplicit false
variable {q n r : ℕ} {T : Type} [Fintype T]
variable {rows : T→Finset (Physical q n)} {X : Finset (Physical q n)} (G : Network rows X)

def privateAtoms : Finset (Atom G) := univ.filter (fun a : Atom G => actual G a=false)

structure PlacedCopies (G : Network rows X) (r : ℕ) where
  copy : Atom G→Finset (Physical q n)
  legal : ∀ a,copy a⊆partite q n r
  short : ∀ a,(copy a).card≤ max 1 (copyWidth q r)
  single : ∀ a,actual G a=true → copy a={a.1}
  free : ∀ a,actual G a=false → Disjoint (copy a) X
  distinct : ∀ a b,a≠b → Disjoint (copy a) (copy b)
  congruent : ∀ a,indicator (copy a)-raw G (fun f => indicator {f}) a∈balancedGroup q r n

def installed (G : Network rows X) (rootRank : ∀ a : Atom G,a.1∈partite q n r)
    (J : Atom G→Finset (Physical q n))
    (work : ∀a∈privateAtoms G,J a⊆partite q n r ∧ (J a).card≤copyWidth q r ∧ Disjoint (J a) X ∧
      (fun e => indicator (J a) e-signUnit (positive G a)*indicator {a.1} e)∈balancedGroup q r n)
    (sep : (privateAtoms G : Set (Atom G)).PairwiseDisjoint J) : PlacedCopies G r where
  copy := fun a => if actual G a then {a.1} else J a
  legal a := by
    cases ha : actual G a <;> simp only [Bool.false_eq_true,if_false,if_true]
    · exact (work a (mem_filter.mpr ⟨mem_univ _,ha⟩)).1
    · exact singleton_subset_iff.mpr (rootRank a)
  short a := by
    cases ha : actual G a <;> simp only [Bool.false_eq_true,if_false,if_true]
    · exact (work a (mem_filter.mpr ⟨mem_univ _,ha⟩)).2.1.trans (le_max_right ..)
    · simp
  single a ha := by simp [ha]
  free a ha := by simpa [ha] using (work a (mem_filter.mpr ⟨mem_univ _,ha⟩)).2.2.1
  distinct a b ne := by
    by_cases ha : actual G a=true <;> by_cases hb : actual G b=true <;> simp only [ha,hb,if_true]
    · exact disjoint_singleton.mpr (fun e => ne (actual_unique G a b ha hb e))
    · exact disjoint_singleton_left.mpr (fun h => disjoint_left.mp (work b (by simp [privateAtoms,hb])).2.2.1 h (actual_mem G a ha))
    · exact disjoint_singleton_right.mpr (fun h => disjoint_left.mp (work a (by simp [privateAtoms,ha])).2.2.1 h (actual_mem G b hb))
    · exact sep (by simp [privateAtoms,ha]) (by simp [privateAtoms,hb]) ne
  congruent a := by
    by_cases ha : actual G a=true
    · have ps : positive G a=true := by
        rcases a with ⟨f,(a|a)⟩
        · cases a <;> cases ha
        · rfl
      simp [ha,raw,ps]
    · have ex := (work a (by simp [privateAtoms,ha])).2.2.2
      cases hp : positive G a <;> simpa [ha,raw,hp,signUnit,Pi.sub_def] using! ex

def PlacedCopies.base (z : PlacedCopies G r) := (privateAtoms G).biUnion z.copy

theorem PlacedCopies.support (z : PlacedCopies G r) : univ.biUnion z.copy=z.base∪X := by
  ext f
  constructor
  · intro h;obtain ⟨a,_,ha⟩ := mem_biUnion.mp h
    by_cases old : actual G a=true
    · rw [z.single a old,mem_singleton] at ha;exact mem_union_right _ (ha ▸ actual_mem G a old)
    · exact mem_union_left _ (mem_biUnion.mpr ⟨a,by simp [privateAtoms,old],ha⟩)
  · intro h;rcases mem_union.mp h with h|h
    · obtain ⟨a,_,ha⟩ := mem_biUnion.mp h;exact mem_biUnion.mpr ⟨a,mem_univ _,ha⟩
    · obtain ⟨a,eq,old⟩ := actual_exists G h
      exact mem_biUnion.mpr ⟨a,mem_univ _,by rw [z.single a old,eq];simp⟩

end DesignThresholds.PartiteList.Choices
