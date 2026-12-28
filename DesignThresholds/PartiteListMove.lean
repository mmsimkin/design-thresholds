module

public import DesignThresholds.PartiteListLink
public import DesignThresholds.PartiteListPush

@[expose] public section

/-! One sparse parent move. A link filling gives one block at its current
root and one block of opposite sign at the parent. They cancel on every type
that omits the moved coordinate. Capacities count both tuples. -/

noncomputable section
namespace DesignThresholds.PartiteList
open Finset
open scoped Classical
variable {ι V : Type*} [Fintype ι] [Fintype V]

def parentMap (i : ι) (parent : V → V) (j : ι) : V → V := if j=i then parent else id

def moveList (i : ι) (parent : V → V) (lists : V → (Other i → V) → ℕ) : (ι → V) → ℕ :=
  assemble i lists + pushBlocks (parentMap i parent) (assemble i lists)

theorem project_sub (S : Finset ι) (w z : (ι → V) → ℤ) (u : S → V) :
    project S (w-z) u = project S w u - project S z u := by simp [project,sum_sub_distrib]

theorem project_add {G : Type*} [AddCommMonoid G] (S : Finset ι) (w z : (ι → V) → G) (u : S → V) :
    project S (w+z) u = project S w u + project S z u := by simp [project,sum_add_distrib]

theorem push_bounded (f : ι → V → V) (y : (ι → V) → ℤ) (L : (ι → V) → ℕ)
    (bound : ∀ v, |y v| ≤ L v) (b : ι → V) : |pushBlocks f y b| ≤ (pushBlocks f L b : ℕ) := by
  unfold pushBlocks fiberSum
  rw [Nat.cast_sum]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun v _ => bound v)

/-- A filling of the signed difference between a target and its pushforward
on every face type, using the same public two-block list for all targets. -/
theorem move_difference {r : ℕ} (i : ι) (parent : V → V) (C : Rows ι V ℕ)
    (lists : V → (Other i → V) → ℕ) (linkFills : ∀ u, Fills r (linkRows i u C) (lists u))
    (x : Rows ι V ℤ) (balanced : Compatible (r+1) x)
    (cap : ∀ S : Finset ι, S.card = r+1 → ∀ u, |x S u| ≤ C S u) :
    ∃ y : (ι → V) → ℤ, (∀ v, |y v| ≤ moveList i parent lists v) ∧
      ∀ S : Finset ι, S.card = r+1 → ∀ u,
        project S y u = x S u - pushRows (parentMap i parent) x S u := by
  choose W bounds service using fun a => linkFills a (linkRows i a x) (compatible_link i a x balanced)
    (fun S sz u => cap (upType i S) (by rw [up_card,sz]) ((upEquiv i S).symm (a,u)))
  let g := assemble i W
  let L := assemble i lists
  let p := parentMap i parent
  have bound (v : ι → V) : |g v| ≤ L v := bounds (v i) _
  have link (S : Finset ι) (inc : i ∈ S) (sz : S.card = r+1) : project S g = x S := by
    have orig := up_down inc
    let T := downType i S
    have eq : upType i T = S := orig
    have card := up_card i T
    rw [eq,sz] at card
    have id : T.card = r := by omega
    have assemble_eq (v : upType i T → V) : project (upType i T) g v = x (upType i T) v := by
      obtain ⟨⟨u,v⟩,rfl⟩ := (upEquiv i T).symm.surjective v
      exact (project_assemble i W T u v).trans (service u T id v)
    exact eq ▸ funext assemble_eq
  refine ⟨g - pushBlocks p g,fun v => ?_,fun S sz u => ?_⟩
  · change |g v - pushBlocks p g v| ≤ ((L v + pushBlocks p L v : ℕ) : ℤ)
    rw [Nat.cast_add]
    exact (abs_sub ..).trans (add_le_add (bound v) (push_bounded p g L bound v))
  · rw [project_sub,project_push]
    by_cases inc : i ∈ S
    · have align := link S inc sz
      change project S g u - fiberSum (mapTuple p S) (project S g) u = x S u - fiberSum (mapTuple p S) (x S) u
      rw [align]
    · have fixed (j) (hj : j ∈ S) : p j = id := by
        have ne : j ≠ i := fun same => inc (same ▸ hj)
        simp [p,parentMap,ne]
      rw [push_untouched p _ S fixed,push_untouched p _ S fixed,sub_self,sub_self]

/-- Add the dense parent filling to the fixed paired link list. -/
theorem fill_step {r : ℕ} (i : ι) (parent : V → V) (C : Rows ι V ℕ)
    (lists : V → (Other i → V) → ℕ) (linkFills : ∀ u, Fills r (linkRows i u C) (lists u))
    (later : (ι → V) → ℕ) (parentFills : Fills (r+1) (pushRows (parentMap i parent) C) later) :
    Fills (r+1) C (moveList i parent lists + later) := by
  intro x balanced cap
  let p := parentMap i parent
  obtain ⟨y,hy,sup⟩ := move_difference i parent C lists linkFills x balanced cap
  obtain ⟨z,hz,sp⟩ := parentFills (pushRows p x) (compatible_push p balanced) (signed_push p x C cap)
  refine ⟨y+z,fun v => ?_,fun S sz u => ?_⟩
  · change |y v + z v| ≤ (((moveList i parent lists v) + later v : ℕ) : ℤ)
    rw [Nat.cast_add]
    exact (abs_add_le ..).trans (add_le_add (hy v) (hz v))
  · rw [project_add,sup S sz,sp S sz]
    exact sub_add_cancel .. 

end DesignThresholds.PartiteList
