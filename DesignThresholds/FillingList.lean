module

public import DesignThresholds.PartiteFilling
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.Pi

@[expose] public section

/-! Filling lists on equal parts. Multiplicities index actual repeated
occurrences. An integer block coefficient of modulus at most its multiplicity
is equivalent to selecting disjoint positive and negative occurrence sets. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset
open scoped Classical
variable {ι V R : Type*} [Fintype ι] [Fintype V]

abbrev Rows (ι V R : Type*) := (I : Finset ι)→(I→V)→R

def restrict {I K : Finset ι} (h : K⊆I) (v : I→V) (k : K) := v ⟨k.val,h k.property⟩

def project [AddCommMonoid R] (I : Finset ι) (z : (ι→V)→R) (u : I→V) :=
  ∑ v∈univ.filter (fun v : ι→V => (fun i : I => v i)=u),z v

def marginal [AddCommMonoid R] {I K : Finset ι} (h : K⊆I) (z : (I→V)→R) (u : K→V) :=
  ∑ v∈univ.filter (fun v : I→V => restrict h v=u),z v

def Compatible [AddCommMonoid R] (r : ℕ) (x : Rows ι V R) :=
  ∀ I J : Finset ι,I.card=r → J.card=r → ∀ (K : Finset ι) (h : K⊆I) (h' : K⊆J) (u : K→V),
    marginal h (x I) u=marginal h' (x J) u

def Fills (r : ℕ) (C : Rows ι V ℕ) (L : (ι→V)→ℕ) : Prop :=
  ∀ x : Rows ι V ℤ,Compatible r x → (∀ I : Finset ι,I.card=r → ∀ u,|x I u|≤C I u) →
    ∃ y : (ι→V)→ℤ,(∀ b,|y b|≤L b) ∧ ∀ I : Finset ι,I.card=r → ∀ u,project I y u=x I u

theorem marginal_project [AddCommMonoid R] {K I : Finset ι} (h : K⊆I) (z : (ι→V)→R) (u : K→V) :
    marginal h (project I z) u=project K z u := by
  classical
  let a (v : ι→V) (i : I) := v i
  let good := univ.filter (fun v : I→V => restrict h v=u)
  have all := sum_fiberwise_eq_sum_filter (univ : Finset (ι→V)) good a z
  calc
    _ = ∑ v∈univ.filter (fun v => a v∈good),z v := all
    _ = _ := by
      unfold project
      congr 1
      ext v
      simp [good,a];rfl

theorem compatible_project [AddCommMonoid R] (r : ℕ) (z : (ι→V)→R) : Compatible r (fun I => project I z) := by
  intro I J _ _ K h h' u
  rw [marginal_project,marginal_project]

omit [Fintype ι] in
theorem compatible_sub {r : ℕ} {x y : Rows ι V ℤ} (hx : Compatible r x) (hy : Compatible r y) :
    Compatible r (fun I u => x I u-y I u) := by
  intro I J hi hj K h h' u
  simp only [marginal,sum_sub_distrib]
  exact congrArg₂ (·-·) (hx I J hi hj K h h' u) (hy I J hi hj K h h' u)

/-- Decode a multiplicity bound into distinct signed occurrence positions. -/
theorem signs_of_bound (N : ℕ) (z : ℤ) (hz : |z|≤N) :
    ∃ s : Fin N→ℤ,(∀ i,s i∈({-1,0,1} : Finset ℤ)) ∧ ∑ i,s i=z := by
  let present := (univ : Finset (Fin N)).filter (fun i => i.val<z.natAbs)
  have nle : z.natAbs≤N := by exact_mod_cast (show (z.natAbs:ℤ)≤N by simpa using hz)
  have count : present.card=z.natAbs := by
    have eq : present=(univ : Finset (Fin z.natAbs)).map (Fin.castLEEmb nle) := by
      ext i
      constructor
      · intro hi
        exact mem_map.mpr ⟨⟨i.val,(mem_filter.mp hi).2⟩,mem_univ _,Fin.ext rfl⟩
      · intro hi
        obtain ⟨u,_,rfl⟩ := mem_map.mp hi
        exact mem_filter.mpr ⟨mem_univ _,u.isLt⟩
    simp [eq]
  refine ⟨fun i => if i∈present then (if z<0 then -1 else 1) else 0,?_,?_⟩
  · intro i;by_cases h : i∈present <;> by_cases n : z<0 <;> simp [h,n]
  · by_cases neg : z<0
    · simp [neg,count,abs_of_neg neg]
    · simp [neg,count,abs_of_nonneg (le_of_not_gt neg)]

end DesignThresholds.PartiteList
