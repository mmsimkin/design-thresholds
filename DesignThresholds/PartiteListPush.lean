module

public import DesignThresholds.FillingList
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! Coordinate pushforwards in the sparse filling induction. Fiber summation
commutes with marginalisation, including on the signed target. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset
open scoped Classical
variable {ι V W R : Type*} [Fintype ι] [Fintype V] [Fintype W]

def fiberSum {A B : Type*} [Fintype A] [DecidableEq B] [AddCommMonoid R] (f : A → B) (z : A → R) (b : B) :=
  ∑ a ∈ univ.filter (fun a => f a = b), z a

theorem fiber_comp {A B C : Type*} [Fintype A] [Fintype B] [DecidableEq B] [DecidableEq C] [AddCommMonoid R]
    (f : A → B) (g : B → C) (z : A → R) (c : C) :
    fiberSum g (fiberSum f z) c = fiberSum (g ∘ f) z c := by
  unfold fiberSum
  rw [sum_fiberwise_eq_sum_filter]
  congr 1
  ext a
  simp [Function.comp_apply]

def mapTuple (f : ι → V → W) (S : Finset ι) (v : S → V) (i : S) : W := f i (v i)

def pushRows [AddCommMonoid R] (f : ι → V → W) (rows : Rows ι V R) : Rows ι W R :=
  fun I => fiberSum (mapTuple f I) (rows I)

def pushBlocks [AddCommMonoid R] (f : ι → V → W) (z : (ι → V) → R) : (ι → W) → R :=
  fiberSum (fun v i => f i (v i)) z

omit [Fintype ι] in
theorem marginal_push [AddCommMonoid R] (f : ι → V → W) (rows : Rows ι V R)
    {S T : Finset ι} (h : S ⊆ T) (u : S → W) :
    marginal h (pushRows f rows T) u = fiberSum (mapTuple f S) (marginal h (rows T)) u := by
  change fiberSum (restrict h) (fiberSum (mapTuple f T) (rows T)) u =
    fiberSum (mapTuple f S) (fiberSum (restrict h) (rows T)) u
  rw [fiber_comp,fiber_comp];rfl

omit [Fintype ι] in
theorem compatible_push [AddCommMonoid R] {r : ℕ} (f : ι → V → W) {rows : Rows ι V R}
    (h : Compatible r rows) : Compatible r (pushRows f rows) := by
  intro S T hs ht U us ut u
  rw [marginal_push,marginal_push]
  exact congrArg (fun F => fiberSum (mapTuple f U) F u) (funext fun v => h S T hs ht U us ut v)

theorem project_push [AddCommMonoid R] (f : ι → V → W) (z : (ι → V) → R) (S : Finset ι) (u : S → W) :
    project S (pushBlocks f z) u = pushRows f (fun I => project I z) S u := by
  change fiberSum (fun v i => v i.val) (fiberSum (fun v i => f i (v i)) z) u =
    fiberSum (mapTuple f S) (fiberSum (fun v (i : S) => v i.val) z) u
  rw [fiber_comp,fiber_comp];rfl

omit [Fintype ι] [Fintype W] in
theorem signed_push (f : ι → V → W) (x : Rows ι V ℤ) (C : Rows ι V ℕ) {r : ℕ}
    (bound : ∀ S : Finset ι, S.card = r → ∀ v, |x S v| ≤ C S v) :
    ∀ S : Finset ι, S.card = r → ∀ u, |pushRows f x S u| ≤ (pushRows f C S u : ℕ) := by
  intro S size u
  unfold pushRows fiberSum
  rw [Nat.cast_sum]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun v _ => bound S size v)

omit [Fintype W] in
theorem tuple_fibers (f : ι → V → W) (b : ℕ)
    (fibers : ∀ i w, (univ.filter (fun v => f i v = w)).card ≤ b)
    (S : Finset ι) (u : S → W) :
    (univ.filter (fun v => mapTuple f S v = u)).card ≤ b^S.card := by
  let fibersAt (i : S) := univ.filter (fun v => f i v = u i)
  have eq : univ.filter (fun v => mapTuple f S v = u) = Fintype.piFinset fibersAt := by
    ext v
    simp [fibersAt,mapTuple,funext_iff]
  rw [eq,Fintype.card_piFinset]
  exact (prod_le_prod (fun (i : S) (_ : i∈univ) => fibers i (u i))).trans_eq (by simp)

omit [Fintype W] in
theorem push_peak (f : ι → V → W) {b K r : ℕ}
    (fibers : ∀ i w, (univ.filter (fun v => f i v = w)).card ≤ b)
    (C : Rows ι V ℕ) (size : ∀ S : Finset ι, S.card = r → ∀ v, C S v ≤ K)
    (S : Finset ι) (s : S.card = r) (u : S → W) : pushRows f C S u ≤ b^r*K := by
  unfold pushRows fiberSum
  apply (sum_le_sum (fun v _ => size S s v)).trans
  rw [sum_const,nsmul_eq_mul]
  exact Nat.mul_le_mul_right K ((tuple_fibers f b fibers S u).trans_eq (by rw [s]))

theorem push_ridge (f : ι → V → W) {b r : ℕ}
    (fibers : ∀ i w, (univ.filter (fun v => f i v = w)).card ≤ b)
    (C : Rows ι V ℕ) {A : ℝ} (nn : 0 ≤ A)
    (ridge : ∀ (T S : Finset ι) (h : S ⊆ T), T.card = r+1 → S.card = r → ∀ v,
      ((marginal h (C T) v : ℕ) : ℝ) ≤ A)
    {T S : Finset ι} (h : S ⊆ T) (rank : T.card = r+1) (small : S.card = r) (u : S → W) :
    ((marginal h (pushRows f C T) u : ℕ):ℝ) ≤ b^r*A := by
  rw [marginal_push]
  unfold fiberSum
  rw [Nat.cast_sum]
  apply (sum_le_sum (fun v _ => ridge T S h rank small v)).trans
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ nn
  exact_mod_cast (tuple_fibers f b fibers S u).trans_eq (by rw [small])

omit [Fintype ι] in
/-- Prior moves of parts outside T do not change a capacity on T. -/
theorem push_untouched [AddCommMonoid R] (f : ι → V → V) (x : Rows ι V R)
    (T : Finset ι) (unchanged : ∀ i∈T, f i = id) (u : T → V) :
    pushRows f x T u = x T u := by
  have same (v : T → V) : mapTuple f T v = v := funext fun i => by simp [mapTuple,unchanged i i.property]
  simp [pushRows,fiberSum,same,sum_filter]

end DesignThresholds.PartiteList
