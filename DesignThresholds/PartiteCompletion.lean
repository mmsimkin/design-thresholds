module

public import DesignThresholds.PartiteFreshBulk
public import DesignThresholds.PartiteSwitchHistory
public import DesignThresholds.Demand

@[expose] public section

/-! Final physical completion of a multiple partite demand. -/
noncomputable section
namespace DesignThresholds.Precover.Partite
open Finset Bulk.Partite RefinedAbsorption
open scoped Classical
variable {q r n : ℕ}

theorem balanced_congr {m h : Face q n→ℕ} (hm : Robust.Balanced q r n m)
    (eq : ∀e∈partite q n r,m e=h e) : Robust.Balanced q r n h := by
  have proj (S : Finset (Fin q)) (size : S∈ordinary q r) (I : Face q n) : Robust.projection m S I=Robust.projection h S I := by
    apply sum_congr rfl
    intro e he
    have rank := (mem_filter.mp (mem_filter.mp he).1).1
    rw [mem_ordinary.mp size] at rank
    exact eq e rank
  intro i hi I hI S hS T hT sub sub'
  rw [←proj S hS,←proj T hT]
  exact hm i hi I hI S hS T hT sub sub'

def subtractFaces (m : Face q n→ℕ) (A : Finset (Face q n)) (e : Face q n) := m e-if e∈A then 1 else 0

theorem balanced_after_installation (m : Face q n→ℕ) {A layers Z : Finset (Face q n)}
    (balanced : Robust.Balanced q r n m) (afford : ∀e∈A,0 < m e) (legal : layers⊆partite q n q)
    (empty : ∃ W⊆layers \ Z,IsDecomposition q r A W) :
    Robust.Balanced q r n (subtractFaces m A) := by
  obtain ⟨W,allowed,dec⟩ := empty
  have bits (e) (he:e∈partite q n r) : degree W e=if e∈A then 1 else 0 := dec.mult_eq e (mem_partite.mp he).1
  have fit (e) (he : e∈partite q n r) : degree W e≤ m e := by
    rw [bits e he]
    split_ifs with inA
    · exact afford e inA
    · exact Nat.zero_le _
  apply balanced_congr (Robust.balanced_sub_degree balanced (allowed.trans (sdiff_subset.trans legal)) fit)
  intro e he
  rw [bits e he]; rfl

private theorem degree_union {V : Type*} [DecidableEq V] {B T : Finset (Finset V)} (h : Disjoint B T) (e : Finset V) :
    degree (B∪T) e=degree B e+degree T e := by
  simp only [degree,filter_union]
  exact card_union_of_disjoint (h.mono (filter_subset ..) (filter_subset ..))

/-- The empty activation certifies balance after subtracting the installation.
After the precover and bulk, their exact common leftover is balanced and can
be activated within the fixed installed layers. -/
theorem complete (m : Face q n→ℕ) (A reserve installed Z early main aux pre : Finset (Face q n))
    (balanced : Robust.Balanced q r n m) (afford : ∀e∈A,0 < m e) (apart : Disjoint A reserve)
    (rank : installed⊆partite q n q)
    (activate : ∀ L⊆reserve,Robust.Balanced q r n (fun e=>if e∈L then 1 else 0) →
      ∃W⊆installed \ Z,IsDecomposition q r (A∪L) W)
    (sampled : pre⊆early) (legal : pre⊆host q (Z∪installed))
    (fit : ∀e∈partite q n r,degree pre e ≤ subtractFaces m A e)
    (positive : ∀e∈reserve,degree pre e<subtractFaces m A e)
    (bulk : Leaves r (fun e=>subtractFaces m A e-degree pre e) reserve
      ((main∪aux)∩host q ((Z∪installed)∪pre))) :
    Robust.Decomposes (partite q n r) Z m (early∪main∪aux∪installed) := by
  have zero : Robust.Balanced q r n (fun e : Face q n=>if e∈(∅ : Finset (Face q n)) then 1 else 0) := by
    intro i hi I hI S hS T hT left right
    simp [Robust.projection]
  have installedBal := balanced_after_installation m balanced afford rank
    (by simpa only [union_empty] using activate ∅ (empty_subset _) zero)
  let rem := fun e=>subtractFaces m A e-degree pre e
  have preBal : Robust.Balanced q r n rem := Robust.balanced_sub_degree installedBal (legal.trans sdiff_subset) fit
  obtain ⟨B,physical,L,sub,counts⟩ := bulk
  have permitted := physical.trans inter_subset_right
  have count (e) (he : e∈partite q n r) : degree B e=rem e-if e∈L then 1 else 0 := counts e he
  have leftPos (e) (he : e∈L) : 0<rem e := Nat.sub_pos_of_lt (positive e (sub he))
  have finalBalance := Robust.balanced_sub_degree preBal (permitted.trans sdiff_subset)
    (fun e he=>(count e he).le.trans (Nat.sub_le ..))
  have admissible : Robust.Balanced q r n (fun e=>if e∈L then 1 else 0) := by
    apply balanced_congr finalBalance
    intro e he
    rw [count e he]
    by_cases saved : e∈L
    · rw [ite_eq_left saved];have pos := leftPos e saved;omega
    · simp [saved]
  obtain ⟨W,used,decomp⟩ := activate L sub admissible
  have before : Disjoint pre B := disjoint_left.mpr fun t hp hb=>(mem_sdiff.mp (permitted hb)).2 (mem_union_right _ hp)
  have after : Disjoint (pre∪B) W := by
    apply disjoint_left.mpr
    intro t inBoth hw
    have inst := (mem_sdiff.mp (used hw)).1
    rcases mem_union.mp inBoth with hp|hb
    · exact (mem_sdiff.mp (legal hp)).2 (mem_union_right _ inst)
    · exact (mem_sdiff.mp (permitted hb)).2 (mem_union_left _ (mem_union_right _ inst))
  refine ⟨pre∪B∪W,?_,?_⟩
  · intro t ht
    rcases mem_union.mp ht with step|hw
    · rcases mem_union.mp step with hp|hb
      · exact mem_sdiff.mpr ⟨mem_union_left _ (mem_union_left _ (mem_union_left _ (sampled hp))),
          fun hz=>(mem_sdiff.mp (legal hp)).2 (mem_union_left _ hz)⟩
      · have samples : t∈early∪main∪aux := by
          rcases mem_union.mp (mem_inter.mp (physical hb)).1 with hm|ha
          · exact mem_union_left _ (mem_union_right _ hm)
          · exact mem_union_right _ ha
        exact mem_sdiff.mpr ⟨mem_union_left _ samples,fun hz=>(mem_sdiff.mp (permitted hb)).2 (mem_union_left _ (mem_union_left _ hz))⟩
    · exact mem_sdiff.mpr ⟨mem_union_right _ (mem_sdiff.mp (used hw)).1,(mem_sdiff.mp (used hw)).2⟩
  · intro e he
    have preFit := fit e he
    have charge : degree W e=if e∈A∪L then 1 else 0 := decomp.mult_eq e (mem_partite.mp he).1
    rw [degree_union after,degree_union before,charge,count e he]
    by_cases installedFace : e∈A <;> by_cases saved : e∈L
    · exact (disjoint_left.mp apart installedFace (sub saved)).elim
    · have pos := afford e installedFace
      simp [rem,subtractFaces,installedFace,saved] at preFit ⊢
      omega
    · have pos := positive e (sub saved)
      simp [rem,subtractFaces,installedFace,saved] at preFit pos ⊢
      omega
    · simp [rem,subtractFaces,installedFace,saved] at preFit ⊢
      omega

end DesignThresholds.Precover.Partite
