module

public import DesignThresholds.VariableConcentration
public import DesignThresholds.BoundedDifferences

@[expose] public section

/-! Erasing tags from independent bits. Distinct roles, lists and bundle
numbers may all contribute to the same physical block. -/
noncomputable section
open Classical
namespace DesignThresholds.VariableBernoulli
variable {E B : Type*} [DecidableEq E] [DecidableEq B]

def unionRate (Q : Finset E) (block : E → B) (w : E → ℝ) (b : B) : ℝ :=
  1-∏ i ∈ Q, if block i=b then 1-w i else 1

theorem expect_congr_rates (Q : Finset E) {w u : E → ℝ} (same : ∀ i ∈ Q, w i = u i)
    (X : Finset E → ℝ) : expect Q w X = expect Q u X := by
  induction Q using Finset.induction_on generalizing X with
  | empty => simp [expect,weight]
  | @insert i Q hi ih =>
    rw [expect_insert hi,expect_insert hi,same i (Finset.mem_insert_self ..)]
    have sub := fun j (hj : j ∈ Q) => same j (Finset.mem_insert_of_mem hj)
    rw [ih sub,ih sub]

/-- Forgetting which copies of a block were retained gives independent
physical block indicators with the displayed union rates. The identity holds
for every statistic of the union, including events that see all unused bits
through their physical projection. -/
theorem expect_physical_union (Q : Finset E) (T : Finset B) (block : E → B)
    (inside : ∀ i ∈ Q, block i ∈ T) (w : E → ℝ) (X : Finset B → ℝ) :
    expect Q w (fun H => X (H.image block)) = expect T (unionRate Q block w) X := by
  induction Q using Finset.induction_on generalizing X with
  | empty =>
    have zero (T : Finset B) (X : Finset B → ℝ) : expect T (fun _ => 0) X = X ∅ := by
      induction T using Finset.induction_on generalizing X with
      | empty => simp [expect,weight]
      | @insert b T hb ih => simp [expect_insert hb,ih]
    simpa [expect,weight,unionRate] using (zero T X).symm
  | @insert i Q hi ih =>
    let b := block i
    let old := unionRate Q block w
    let new := unionRate (insert i Q) block w
    have ib : b ∈ T := inside i (Finset.mem_insert_self ..)
    have nb := Finset.notMem_erase b T
    have sub := fun j (hj : j ∈ Q) => inside j (Finset.mem_insert_of_mem hj)
    have same (t : B) (ht : t ∈ T.erase b) : new t = old t := by
      have ne : block i ≠ t := (Finset.mem_erase.mp ht).1.symm
      simp [new,old,unionRate,Finset.prod_insert hi,ne]
    have update : new b = old b + w i - old b*w i := by
      dsimp [new,old,unionRate,b]
      rw [Finset.prod_insert hi,ite_eq_left rfl]; ring
    rw [expect_insert hi]
    simp_rw [Finset.image_insert]
    rw [ih sub X,ih sub (fun H => X (insert b H))]
    change (1-w i)*expect T old X+w i*expect T old (fun H => X (insert b H)) = expect T new X
    conv => lhs; rw [← Finset.insert_erase ib]
    conv => rhs; rw [← Finset.insert_erase ib]
    rw [expect_insert nb,expect_insert nb,expect_insert nb]
    rw [expect_congr_rates _ same,expect_congr_rates _ same,update]
    simp only [Finset.insert_idem]
    ring

/-- Marginals of the erased physical sample lie in [0,1], with the elementary
union bound by the total rate of that block's tagged bits. -/
theorem unionRate_bounds (Q : Finset E) (block : E → B) (w : E → ℝ)
    (lo : ∀ i ∈ Q, 0 ≤ w i) (hi : ∀ i ∈ Q, w i ≤ 1) (b : B) :
    0 ≤ unionRate Q block w b ∧ unionRate Q block w b ≤ 1 ∧
      unionRate Q block w b ≤ ∑ i ∈ Q, if block i=b then w i else 0 := by
  induction Q using Finset.induction_on with
  | empty => simp [unionRate]
  | @insert i Q fresh ih =>
    obtain ⟨x,y,z⟩ := ih (fun j hj => lo j (Finset.mem_insert_of_mem hj))
      (fun j hj => hi j (Finset.mem_insert_of_mem hj))
    have a := lo i (Finset.mem_insert_self ..)
    have h := hi i (Finset.mem_insert_self ..)
    by_cases eq : block i=b
    · have update : unionRate (insert i Q) block w b =
          unionRate Q block w b + w i*(1-unionRate Q block w b) := by
        simp [unionRate,Finset.prod_insert fresh,eq]; ring
      rw [update,Finset.sum_insert fresh,ite_eq_left eq]
      refine ⟨add_nonneg x (mul_nonneg a (sub_nonneg.mpr y)),?_,?_⟩
      · nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr y)]
      · nlinarith only [z,mul_nonneg a x]
    · simpa [unionRate,Finset.prod_insert fresh,Finset.sum_insert fresh,eq] using And.intro x (And.intro y z)

/-- Stochastic domination after erasing tags, with arbitrary overlapping
physical uses and coordinate-specific source probabilities. -/
theorem expect_mono_rates (T : Finset B) {w u : B → ℝ} (lo : ∀ b ∈ T, 0 ≤ w b)
    (inc : ∀ b ∈ T, w b ≤ u b) (hi : ∀ b ∈ T, u b ≤ 1)
    (X : Finset B → ℝ) (mono : Monotone X) : expect T w X ≤ expect T u X := by
  induction T using Finset.induction_on generalizing X with
  | empty => simp [expect,weight]
  | @insert b T fresh ih =>
    have sub (b') (hb : b' ∈ T) : b' ∈ insert b T := Finset.mem_insert_of_mem hb
    have lo' := fun i hi => lo i (sub i hi)
    have inc' := fun i hi => inc i (sub i hi)
    have hi' := fun i ht => hi i (sub i ht)
    have rec₀ := ih lo' inc' hi' X mono
    have rec₁ := ih lo' inc' hi' (fun H => X (insert b H)) (fun _ _ h => mono (Finset.insert_subset_insert _ h))
    have step := expect_mono T (fun i ht => (lo' i ht).trans (inc' i ht)) hi'
      (fun H _ => mono (Finset.subset_insert b H))
    have lower := lo b (Finset.mem_insert_self ..)
    have grow := inc b (Finset.mem_insert_self ..)
    have upper := hi b (Finset.mem_insert_self ..)
    rw [expect_insert fresh,expect_insert fresh]
    linarith only [mul_nonneg (sub_nonneg.mpr grow) (sub_nonneg.mpr step),
      mul_le_mul_of_nonneg_left rec₀ (sub_nonneg.mpr (grow.trans upper)),mul_le_mul_of_nonneg_left rec₁ lower]

end DesignThresholds.VariableBernoulli
