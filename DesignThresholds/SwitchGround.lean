module

public import DesignThresholds.OrderedExtensions

@[expose] public section

/-! Good full-demand faces and physical extension records for §6. -/
noncomputable section
namespace DesignThresholds.Switch
open Finset Cascade
open scoped Classical
variable {q r n lam : ℕ} {ζ : ℝ} {O : Set (Finset (Fin n))}
variable {m : Finset (Fin n) → ℕ} {Z : Finset (Finset (Fin n))}

/-- The good physical r-faces with full original demand. -/
def plus {n : ℕ} (r : ℕ) (O : Set (Finset (Fin n))) (m : Finset (Fin n) → ℕ) (lam : ℕ) :=
  (ordinary n r).filter fun f => Robust.GoodFace O f ∧ m f=lam

def records {n : ℕ} (r : ℕ) (O : Set (Finset (Fin n))) (m : Finset (Fin n) → ℕ) (lam : ℕ) :=
  initialHoles (ordinary n) O r ∪ Robust.defects O (ordinary n r) m lam

theorem empty_survives (hr : 0<r) (hO : ∅∈O) :
    Survives (records r O m lam) ∅ := by
  intro T ht sub
  obtain rfl : T=∅ := subset_empty.mp sub
  rcases mem_union.mp ht with hole | defect
  · exact (mem_filter.mp hole).2.2.2.1 hO
  · have sz := mem_ordinary.mp (mem_filter.mp defect).1
    simp at sz
    omega

theorem survives_of_plus {Q : Finset (Fin n)} (le : r≤Q.card) (all : Q.powersetCard r ⊆ plus r O m lam) :
    Survives (records r O m lam) Q := by
  intro T ht sub
  rcases mem_union.mp ht with hole | defect
  · obtain ⟨small,_,out,_⟩ := (mem_filter.mp hole).2
    obtain ⟨F,tf,fq,sz⟩ := exists_subsuperset_card_eq sub small.le le
    have fg := (mem_filter.mp (all (mem_powersetCard.mpr ⟨fq,sz⟩))).2.1
    exact out (fg T (Finset.ssubset_iff_subset_ne.mpr ⟨tf,fun eq => by rw [eq,sz] at small; omega⟩))
  · obtain ⟨rank,_,neq⟩ := mem_filter.mp defect
    exact neq (mem_filter.mp (all (mem_powersetCard.mpr ⟨sub,mem_ordinary.mp rank⟩))).2.2

theorem plus_of_survives (data : Robust.Instance (ordinary n) {univ} q r lam n ζ O m Z)
    {Q f : Finset (Fin n)} (live : Survives (records r O m lam) Q) (sub : f⊆Q) (size : f.card=r) :
    f∈plus r O m lam := by
  have good : Robust.GoodFace O f := by
    intro T hT
    apply (initial_survives data.downward ((card_lt_card hT).trans_eq size) (fun _ _ => mem_ordinary.mpr rfl)).mp
    exact fun R hR rt => live R (mem_union_left _ hR) (rt.trans (hT.1.trans sub))
  refine mem_filter.mpr ⟨mem_ordinary.mpr size,good,?_⟩
  by_contra neq
  exact live f (mem_union_right _ (mem_filter.mpr ⟨mem_ordinary.mpr size,good,neq⟩)) sub

theorem records_load (data : Robust.Instance (ordinary n) {univ} q r lam n ζ O m Z)
    (hζ : 0≤ζ) (T : Finset (Fin n)) :
    extensionLoad (records r O m lam) T ≤ 2*(ζ*n) := by
  let low := initialHoles (ordinary n) O r
  let top := Robust.defects O (ordinary n r) m lam
  have lo : extensionLoad low T ≤ ζ*n := by
    have b := initial_hole_load data (fun v => ⟨univ,mem_singleton_self _,mem_univ v⟩) hζ T
    simpa [low,extensionLoad] using b
  have hi : extensionLoad top T ≤ ζ*n := by
    let inc := top.filter (fun S => S.card=T.card+1 ∧ T⊆S)
    by_cases h : inc.Nonempty
    · obtain ⟨S,hS⟩ := h
      obtain ⟨inTop,sz,_⟩ := mem_filter.mp hS
      have rank := mem_ordinary.mp (mem_filter.mp inTop).1
      have incSub : inc ⊆ top.filter (T⊆·) := fun _ he => mem_filter.mpr ⟨(mem_filter.mp he).1,(mem_filter.mp he).2.2⟩
      exact (Nat.cast_le.mpr (card_le_card incSub)).trans (data.sparse T (mem_ordinary.mpr (by omega)))
    · change (inc.card:ℝ) ≤ _
      rw [not_nonempty_iff_eq_empty.mp h]; simp; positivity
  have h : extensionLoad (records r O m lam) T ≤ extensionLoad low T+extensionLoad top T := by
    dsimp [records,extensionLoad,low,top]
    rw [filter_union]
    exact_mod_cast card_union_le ..
  linarith only [h,lo,hi]

end DesignThresholds.Switch
