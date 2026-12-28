module

public import DesignThresholds.PrivateLabels

@[expose] public section

namespace DesignThresholds.Template.Copies
open Signed ReservePattern

section Linear
variable {V : Type*} [DecidableEq V] {U : Finset V} {q r : ℕ}

private theorem row_congr {x y : Weights V} (h : ∀ t ∈ U.powersetCard r, x t = y t)
    (hy : Divisible U q r y) : Divisible U q r x := by
  intro I sub lt
  have eq : project U r x I = project U r y I :=
    Finset.sum_congr rfl fun t ht => h t (Finset.mem_filter.mp ht).1
  rw [eq]
  exact hy I sub lt

theorem boundary_divides (B : Finset V) (inside : B ⊆ U) (size : B.card = q) :
    Divisible U q r (indicator (B.powersetCard r)) := by
  apply row_congr _ (divisible_boundary U q r (fun t => if t=B then 1 else 0))
  intro t ht
  rw [project_eq_sum]
  have hb : B ∈ U.powersetCard q := Finset.mem_powersetCard.mpr ⟨inside,size⟩
  rw [Finset.sum_eq_single_of_mem B hb]
  · simp [indicator,(Finset.mem_powersetCard.mp ht).2]
  · intro z _ ne
    simp [ne]

private theorem divisible_sum {ι : Type*} (A : Finset ι) (x : ι → Weights V)
    (ok : ∀ i∈A, Divisible U q r (x i)) : Divisible U q r (fun t => ∑ i∈A, x i t) := by
  intro I sub small
  rw [project,Finset.sum_comm]
  exact Finset.dvd_sum fun i hi => ok i hi I sub small

private theorem divisible_sub {x y : Weights V} (hx : Divisible U q r x) (hy : Divisible U q r y) :
    Divisible U q r (fun t => x t - y t) := by
  intro I sub small
  rw [project_sub]
  exact dvd_sub (hx I sub small) (hy I sub small)

end Linear

variable {q r : ℕ} {V : Type*} [DecidableEq V]

/-- The negative copy plus the original face, and the positive copy minus it,
satisfy every inclusion congruence, with no assumptions on unqueried faces. -/
theorem placed_divisible (U : Finset V) (root : Finset (Fin q)) (hr : root ∈ ordinary q r)
    (p : Position q ↪ V) (inside : ∀ f ∈ ordinary q r, (block root f).map p ⊆ U) :
    Divisible U q r (fun T => indicator (familyMap p (negative (r:=r) root)) T + indicator {(fixed root).map p} T) ∧
    Divisible U q r (fun T => indicator (familyMap p (positive (r:=r) root)) T - indicator {(fixed root).map p} T) := by
  have boundary (f) (hf : f ∈ ordinary q r) : Divisible U q r
      (indicator (((block root f).map p).powersetCard r)) :=
    boundary_divides _ (inside f hf) (by rw [Finset.card_map,card_block])
  exact ⟨row_congr (fun t _ => (placed_identities root p hr t).1) (boundary root hr),
    row_congr (fun t _ => (placed_identities root p hr t).2)
      (divisible_sub (divisible_sum _ _ (fun i hi => boundary i (Finset.mem_erase.mp hi).2)) (boundary root hr))⟩

/-- The copies belonging to one signed occurrence form a divisible piece.
The common sign is an integer coefficient so both orientations use the same identity. -/
theorem occurrence_divisible (U B : Finset V) (q r : ℕ) (inside : B ⊆ U) (size : B.card = q)
    (copies : Finset V → Finset (Finset V)) (sign : ℤ)
    (separate : ∀ f∈B.powersetCard r, ∀ g∈B.powersetCard r, f ≠ g → Disjoint (copies f) (copies g))
    (congruent : ∀ f∈B.powersetCard r, Divisible U q r
      (fun t => indicator (copies f) t - sign * indicator {f} t)) :
    Divisible U q r (indicator ((B.powersetCard r).biUnion copies)) := by
  classical
  let H := B.powersetCard r
  have total := divisible_sum H _ congruent
  have id (t : Finset V) : indicator (H.biUnion copies) t =
      (∑ f∈H, (indicator (copies f) t - sign * indicator {f} t)) + sign * indicator H t := by
    rw [Finset.sum_sub_distrib,←Finset.mul_sum,indicator_union H copies separate]
    have one : (∑ f∈H, indicator {f} t) = indicator H t := by simp [indicator]
    rw [one]
    omega
  intro I hi sz
  have eq : project U r (indicator (H.biUnion copies)) I =
      project U r (fun t => ∑ f∈H, (indicator (copies f) t - sign * indicator {f} t)) I +
        sign * project U r (indicator H) I := by
    rw [congrArg (fun x => project U r x I) (funext id),project_add]
    simp [project,Finset.mul_sum]
  rw [eq]
  exact dvd_add (total I hi sz) (dvd_mul_of_dvd_right (boundary_divides B inside size I hi sz) sign)

/-- Opposite signed copies of the same ingredient give a divisible simple
piece. The second grouping also permits the actual ingredient as positive copy. -/
theorem pair_divisible (U : Finset V) (q r : ℕ) (pos neg : Finset (Finset V)) (root : Finset V)
    (separate : Disjoint pos neg)
    (hp : Divisible U q r (fun T => indicator pos T - indicator {root} T))
    (hn : Divisible U q r (fun T => indicator neg T + indicator {root} T)) :
    Divisible U q r (indicator (pos ∪ neg)) := by
  have eq (T : Finset V) : indicator (pos ∪ neg) T =
      (indicator pos T - indicator {root} T) + (indicator neg T + indicator {root} T) := by
    by_cases h : T∈pos
    · have n := Finset.disjoint_left.mp separate h
      simp [indicator,h,n]
    · simp [indicator,h]
  intro I sub sz
  rw [show project U r (indicator (pos ∪ neg)) I =
    project U r (fun T => indicator pos T - indicator {root} T) I +
    project U r (fun T => indicator neg T + indicator {root} T) I from
      (congrArg (fun x => project U r x I) (funext eq)).trans (project_add ..)]
  exact dvd_add (hp I sub sz) (hn I sub sz)

end DesignThresholds.Template.Copies
