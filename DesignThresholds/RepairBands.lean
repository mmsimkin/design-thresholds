module

public import DesignThresholds.LowRepair

@[expose] public section

/-! A single installation on an exposed history, valid at every eligible
prefix for every completion of the unrevealed arrival marks. -/
noncomputable section
namespace DesignThresholds.Process.LowRepair
open Finset Bulk
open scoped Classical
variable {V Ω : Type} [DecidableEq V]

theorem build_bands (Q F L : Finset (Finset V)) (r lam : ℕ) (shape : ∀e∈F,e.card=r) (low : L⊆F)
    (priority : Q≃Fin Q.card) (band : Ω→ℕ) (reference : Q→Ω) (cutoff : ℕ) (late : Finset Q)
    (observed : ∀ e∈L,∀ i∈Product.star (blockFaces Q r) e,i∈late ↔ band (reference i)≤cutoff)
    (enough : ∀e∈L,lam≤(late∩Product.star (blockFaces Q r) e).card)
    (path : ¬LowPath (blockFaces Q r) F late (·∈L)) (overlap : ¬LowOverlap (blockFaces Q r) F late (·∈L)) :
    ∃ R : LowRepair Q F L lam, R.blocks ⊆ late.map (Function.Embedding.subtype _) ∧
      ∀ actual : Q→Ω, (∀e∈L,∀i∈Product.star (blockFaces Q r) e,band (actual i)=band (reference i)) →
      ∀ k : ℕ,(∀e∈L,lam≤degree (initial Q (Arrival.order priority band actual) k) e) →
      R.blocks⊆initial Q (Arrival.order priority band actual) k := by
  let ord := Arrival.order priority band reference
  obtain ⟨R,inc,all⟩ := build Q F L r lam shape low late (fun i=>(ord i).val)
    (fun _ _ eq=>ord.injective (Fin.ext eq)) enough path overlap
  refine ⟨R,inc,?_⟩
  intro actual agree k covers
  let π := Arrival.order priority band actual
  let A := univ.filter (fun i : Q=>(π i).val<k)
  have mapped : A.map (Function.Embedding.subtype _) = initial Q π k := by
    unfold initial;simp only [A,map_eq_image,univ_eq_attach];rfl
  rw [←mapped]
  apply all A
  · intro e he
    rw [←projected_degree A (shape e (low he)),mapped]
    exact covers e he
  · intro e he i il j ja outside
    have iStar := (mem_inter.mp il).2
    have jStar := (mem_inter.mp ja).2
    have before : π j<π i := by
      have large : k≤(π i).val := by simpa [A] using outside
      have jk := (mem_filter.mp (mem_inter.mp ja).1).2
      change (π j).val<(π i).val
      exact lt_of_lt_of_le jk large
    have split := (Arrival.order_lt priority band actual j i).mp before
    rw [agree e he j jStar,agree e he i iStar] at split
    have first := (Arrival.order_lt priority band reference j i).mpr split
    have cap := (observed e he i iStar).mp (mem_inter.mp il).1
    exact ⟨(observed e he j jStar).mpr (split.elim (fun h=>h.le.trans cap) (fun h=>h.1 ▸ cap)),first⟩

end DesignThresholds.Process.LowRepair
