module

public import DesignThresholds.PartitePoolChance
public import DesignThresholds.PartiteSharingTail

@[expose] public section

/-! Simultaneous physical loads after embedding the extra labels of each link
into a single common pool in each part. The unpermuted alphabet is fixed. -/
noncomputable section
namespace DesignThresholds.PartiteList.Sharing
open Finset Bulk.Product
open scoped Classical
variable {ι I O V : Type*} [Fintype ι] [Fintype I] [Fintype O] [Fintype V]

def scope (t : Test ι O V) : Finset ι := univ.filter (fun i => (t i).isSome)

def pull (s : Draw ι V) (t : Test ι O V) : Test ι O V :=
  fun i => (t i).map (Sum.map id (s i).symm)

omit [Fintype O] [Fintype V] in
theorem scope_pull (s : Draw ι V) (t : Test ι O V) : scope (pull s t) = scope t := by
  ext i; cases h : t i <;> simp [scope,pull,h]

omit [Fintype ι] [Fintype O] [Fintype V] in
theorem fits_pull (s : Draw ι V) (t : Test ι O V) (b : ι → O ⊕ V) :
    fits t (relabel s b) ↔ fits (pull s t) b := by
  unfold fits
  apply forall_congr'
  intro i
  cases hb : b i <;> rcases ht : t i with _ | (_|_) <;>
    simp [relabel,pull,accepts,hb,ht,Equiv.eq_symm_apply]

def raw (L : (ι → O ⊕ V) → ℕ) (t : Test ι O V) : ℕ :=
  ∑ b, if fits t b then L b else 0

def load (L : (ι → O ⊕ V) → ℕ) (s : Draw ι V) (t : Test ι O V) : ℕ :=
  ∑ b, if fits t (relabel s b) then L b else 0

def oldCount (L : (ι → O ⊕ V) → ℕ) (t : Test ι O V) : ℕ :=
  ∑ b, if agrees t b then L b else 0

theorem load_pull (L : (ι → O ⊕ V) → ℕ) (s : Draw ι V) (t : Test ι O V) :
    load L s t = raw L (pull s t) := by
  unfold raw load
  exact sum_congr rfl fun b _ => if_congr (fits_pull ..) rfl rfl

/-- Mean of a link load under the independent uniform per-part pool shuffles. -/
theorem mean_load [Nonempty V] (L : (ι → O ⊕ V) → ℕ) (t : Test ι O V) :
    ∑ s, weight ι V s * (load L s t : ℝ) ≤
      oldCount L t * (Fintype.card V:ℝ)⁻¹^(fresh t).card := by
  simp only [load,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,mul_sum]
  rw [sum_comm]
  simp only [oldCount,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,sum_mul]
  apply sum_le_sum
  intro b _
  have coin := mul_le_mul_of_nonneg_right (chance t b) (Nat.cast_nonneg (L b) (α := ℝ))
  simp only [sum_mul,ite_mul,zero_mul] at coin
  simp only [mul_ite,mul_zero]
  convert coin using 1
  by_cases h : agrees t b <;> simp [h,mul_comm]

def law (I ι V : Type*) [Fintype ι] [Fintype V] : Law (fun _ : I => Draw ι V) where
  p _ := weight ι V
  nonneg _ _ := prod_nonneg fun _ _ => by simp [partWeight]
  total _ := total

/-- A single simultaneous family of independent pool shuffles. Each link's
whole list is one bounded random variable, even when its occurrences are
repeated or depend on the same label. -/
theorem share [Nonempty V] (lists : I → (ι → O ⊕ V) → ℕ) (tests : Finset (Test ι O V))
    (H : ℝ) (hp : 0 < H) (cap : ∀ t ∈ tests, ∀ i t', scope t' = scope t → (raw (lists i) t' : ℝ) ≤ H) :
    ∃ draw : I → Draw ι V, ∀ t ∈ tests, ((∑ i, load (lists i) (draw i) t : ℕ) : ℝ) ≤
      2 * ((∑ i, oldCount (lists i) t : ℕ) : ℝ) * (Fintype.card V : ℝ)⁻¹^(fresh t).card +
      H * Real.log (tests.card + 1) := by
  let X (t : Test ι O V) (i : I) (o : Draw ι V) : ℝ := load (lists i) o t
  have range (t) (ht : t∈tests) (i o) : 0 ≤ X t i o ∧ X t i o ≤ H := by
    refine ⟨Nat.cast_nonneg _,?_⟩
    change (load _ o t : ℝ) ≤ H
    rw [load_pull]
    exact cap t ht i _ (scope_pull ..)
  obtain ⟨draw,ok⟩ := simultaneous_loads (law I ι V) tests X H hp range
  refine ⟨draw,fun t ht => ?_⟩
  have h := ok t ht
  have means := sum_le_sum (fun i (_ : i ∈ univ) => mean_load (lists i) t)
  rw [←sum_mul] at means
  change (∑ i, mean (law I ι V) (X t) i) ≤ _ at means
  rw [Nat.cast_sum,Nat.cast_sum,mul_assoc]
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left means (by norm_num : (0:ℝ) ≤ 2)) le_rfl)

end DesignThresholds.PartiteList.Sharing
