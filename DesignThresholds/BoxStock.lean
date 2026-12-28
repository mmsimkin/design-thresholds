module

public import DesignThresholds.TypeShapes

@[expose] public section

/-! The finite rank-by-rank box stock supplies every allowable signed
target before the complementary coordinates are placed. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset PartiteBox Matrix
open scoped Classical
variable {A : Type} [Fintype A]

theorem stock_fills (k : ℕ) (C : (A→(Tower.graph k).Node)→ℕ) (alt : UnitIndex C→A→(Tower.graph k).Node)
    (earlier : Finset (Finset A)) (prior : Tensor.Admissible earlier univ) (B : ℕ)
    (cap : ∀ S : Finset A,S.Nonempty → ∀ w,Peaks.load univ (fun t : UnitIndex C => t.1) alt S w≤4^Fintype.card A*B+1)
    (x : (A→(Tower.graph k).Node)→ℤ) (zero : Tensor.ZeroProjections earlier x) (bound : ∀ u,|x u|≤C u) :
    let L := stockOf C alt (Tower.graph k).ends earlier (repairWidth (Fintype.card A) B)
    ∃ z : L.Tag→ℤ,(∀ t,|z t|≤1) ∧ ∀ w,∑ t,z t*(L.shape t).value w=x w := by
  let g := Tower.graph k
  letI : Nonempty g.Node := ⟨g.top 0⟩
  let shape (t : UnitIndex C) := peakBox t.1 (alt t)
  obtain ⟨s,unit,counts⟩ := unit_signs C x bound
  let left (w : A → g.Node) := ∑ t,s t*(shape t).value w
  let residual (w : A → g.Node) := x w-left w
  have still : Tensor.ZeroProjections earlier residual := zero_remainder earlier x zero univ shape s (fun _ _ => prior)
  let H := 2^Fintype.card A*(4^Fintype.card A*B+1)
  have small (w : A → g.Node) : |(residual w:ℝ)|≤H := by
    exact_mod_cast peak_residual univ (fun t : UnitIndex C => t.1) alt s (fun t _ => unit t) x (fun u => (sum_congr rfl (fun t _ => by by_cases hit : t.1=u <;> simp [hit])).trans (counts u)) _ cap w
  obtain ⟨y,sol,height⟩ := Tensor.tower_box k earlier residual still (Nat.cast_nonneg H) small
  let N := repairWidth (Fintype.card A) B
  have upper (c) : |y c|≤(N:ℤ) := by
    have est : |(y c:ℝ)|≤(N:ℝ) := by
      refine (height c).trans ?_
      dsimp [N,repairWidth,H]
      push_cast
      gcongr; norm_num
    exact_mod_cast est
  choose s' signed ys using fun c => signs_of_bound N (y c) (upper c)
  refine ⟨Sum.elim s (fun ci => s' ci.1 ci.2),?_,?_⟩
  · rintro (t|⟨c,i⟩)
    · exact unit t
    · have valid := signed c i
      rcases mem_insert.mp valid with h | h
      · simp [h]
      · rcases mem_insert.mp h with h | h
        · simp [h]
        · simp [mem_singleton.mp h]
  · intro w
    change (∑ t : UnitIndex C ⊕ (Tensor.Column g.Node g.Edge earlier × Fin N), (Sum.elim s (fun ci => s' ci.1 ci.2) t)*((stockOf C alt g.ends earlier N).shape t).value w)=x w
    rw [Fintype.sum_sum_type]
    change left w+(∑ ci : Tensor.Column g.Node g.Edge earlier × Fin N,s' ci.1 ci.2*(columnBox g.ends ci.1.val).value w)=x w
    rw [←univ_product_univ,sum_product]
    change left w+(∑ c,∑ i,s' c i*(columnBox g.ends c.val).value w)=x w
    simp only [←sum_mul,ys]
    have cell (c : Tensor.Column g.Node g.Edge earlier) : (columnBox g.ends c.val).value w=Tensor.matrix g.ends earlier w c :=
      column_projection g.ends earlier c w
    simp only [cell]
    have eq := congrFun sol w
    change (∑ c,Tensor.matrix g.ends earlier w c*y c)=x w-left w at eq
    simp_rw [mul_comm (y _) _]
    rw [eq]
    ring

theorem box_stock (k : ℕ) (earlier : Finset (Finset A)) (prior : Tensor.Admissible earlier univ)
    (C : (A→(Tower.graph k).Node)→ℕ) (B : ℕ) (size : 2≤Fintype.card (Tower.graph k).Node) (line : lineBound C B) :
    ∃ L : Stock A (Tower.graph k).Node,
      (∀ t,Tensor.Admissible earlier (L.shape t).delta) ∧
      (∀ w,L.load w≤C w+spill (Fintype.card A) B) ∧
      ∀ x : (A→(Tower.graph k).Node)→ℤ, Tensor.ZeroProjections earlier x → (∀ u,|x u|≤C u) →
        ∃ z : L.Tag→ℤ,(∀ t,|z t|≤1) ∧ ∀ w,∑ t,z t*(L.shape t).value w=x w := by
  obtain ⟨alt,_,cap⟩ := choose_peaks C B size line
  exact ⟨_,stock_admissible C alt _ earlier prior _,stock_load C alt _ earlier (Tower.graph_degree k) B cap,
    stock_fills k C alt earlier prior B cap⟩

end DesignThresholds.PartiteList
