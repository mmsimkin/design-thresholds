module

public import DesignThresholds.Isolation
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Inclusive projections of signed ordinary face arrays in §4. Arrays are
evaluated on physical finite sets. Their rank and ambient vertices are explicit. -/
namespace DesignThresholds.Template.Signed
variable {V : Type*} [DecidableEq V]

abbrev Weights (V : Type*) := Finset V → ℤ

/-- Sum the coefficients of all rank-k faces of U containing I. -/
def project (U : Finset V) (k : ℕ) (x : Weights V) (I : Finset V) : ℤ :=
  ∑ T ∈ star (U.powersetCard k) I, x T

/-- The complete ordinary inclusion-lattice congruences. -/
def Divisible (U : Finset V) (a b : ℕ) (x : Weights V) :=
  ∀ I ⊆ U, I.card < b → (((a-I.card).choose (b-I.card):ℕ):ℤ) ∣ project U b x I

theorem project_sub (U : Finset V) (k : ℕ) (x y : Weights V) (I : Finset V) :
    project U k (fun T => x T-y T) I = project U k x I - project U k y I :=
  Finset.sum_sub_distrib x y

theorem project_add (U : Finset V) (k : ℕ) (x y : Weights V) (I : Finset V) :
    project U k (fun T => x T+y T) I = project U k x I + project U k y I :=
  Finset.sum_add_distrib

theorem project_eq_sum (U : Finset V) (k : ℕ) (x : Weights V) (I : Finset V) :
    project U k x I = ∑ T ∈ U.powersetCard k, if I ⊆ T then x T else 0 := by
  classical
  exact Finset.sum_filter ..

private theorem intermediate (U T I : Finset V) (k : ℕ) (ht : T ⊆ U) :
    (star (U.powersetCard k) I).filter (· ⊆ T) = star (T.powersetCard k) I := by
  ext S
  simp only [star,Finset.mem_filter,Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨⟨_,sz⟩,inc⟩,sub⟩
    exact ⟨⟨sub,sz⟩,inc⟩
  · rintro ⟨⟨sub,sz⟩,inc⟩
    exact ⟨⟨⟨sub.trans ht,sz⟩,inc⟩,sub⟩

/-- Composition retains the binomial multiplicity of every intermediate face. -/
theorem project_comp (U : Finset V) (a b : ℕ) (x : Weights V) (I : Finset V) (hi : I.card ≤ b) :
    project U b (project U a x) I =
      ((a-I.card).choose (b-I.card):ℤ) * project U a x I := by
  classical
  change (∑ S ∈ star (U.powersetCard b) I, project U a x S) = _
  simp_rw [project_eq_sum U a x]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T ht
  have sub := (Finset.mem_powersetCard.mp ht).1
  have rank := (Finset.mem_powersetCard.mp ht).2
  rw [← Finset.sum_filter (· ⊆ T) (fun _ => x T),intermediate U T I b sub,Finset.sum_const,nsmul_eq_mul]
  by_cases inc : I ⊆ T
  · rw [ite_eq_left inc,card_star_powersetCard T I inc hi,rank]
  · have em : star (T.powersetCard b) I = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun S h =>
      inc ((Finset.mem_filter.mp h).2.trans (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h).1).1)
    simp [em,inc]

theorem divisible_boundary (U : Finset V) (a b : ℕ) (x : Weights V) :
    Divisible U a b (project U a x) := by
  intro I _ hi
  rw [project_comp U a b x I hi.le]
  exact dvd_mul_right ..

theorem Divisible.sub_boundary {U : Finset V} {a b : ℕ} {x : Weights V}
    (hx : Divisible U a b x) (block : Weights V) :
    Divisible U a b (fun T => x T - project U a block T) := by
  intro I hi sz
  rw [project_sub]
  exact dvd_sub (hx I hi sz) (divisible_boundary U a b block I hi sz)

/-- Each j-subface of a fixed S is counted once for every intermediate k-face. -/
theorem sum_subfaces (S : Finset V) {j k : ℕ} (hj : j ≤ k) (x : Weights V) :
    (∑ T ∈ S.powersetCard k, ∑ I ∈ T.powersetCard j, x I) =
      ((S.card-j).choose (k-j):ℤ) * ∑ I ∈ S.powersetCard j, x I := by
  classical
  have inner (T : Finset V) (ht : T ∈ S.powersetCard k) :
      (∑ I ∈ T.powersetCard j, x I) = ∑ I ∈ S.powersetCard j, if I ⊆ T then x I else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext I
    simp only [Finset.mem_filter,Finset.mem_powersetCard]
    exact ⟨fun h => ⟨⟨h.1.trans (Finset.mem_powersetCard.mp ht).1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  rw [Finset.sum_congr rfl inner,Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I hI
  obtain ⟨sub,sz⟩ := Finset.mem_powersetCard.mp hI
  rw [← Finset.sum_filter (I ⊆ ·) (fun _ => x I),Finset.sum_const,nsmul_eq_mul]
  change ((star (S.powersetCard k) I).card:ℤ)*_ = _
  rw [card_star_powersetCard S I sub (sz ▸ hj),sz]

variable {A : Type*} [DecidableEq A]

/-- The desired j-projection of the record at the abstract set S, on a
physical face I. The abstract and physical label spaces may differ. -/
def subfaceSum (P : Finset A → Weights V) (S : Finset A) (j : ℕ) : Weights V :=
  fun I => ∑ T ∈ S.powersetCard j, P T I

theorem project_subfaceSum (U : Finset V) (S : Finset A) (P : Finset A → Weights V)
    {j k : ℕ} (hj : j ≤ k) {I : Finset V}
    (prior : ∀ T ∈ S.powersetCard k, project U k (P T) I = subfaceSum P T j I) :
    project U k (subfaceSum P S k) I = ((S.card-j).choose (k-j):ℤ)*subfaceSum P S j I := by
  unfold project subfaceSum
  rw [Finset.sum_comm]
  exact (Finset.sum_congr rfl prior).trans (sum_subfaces S hj (fun J => P J I))

/-- Successive-level target arrays satisfy all the integer congruences,
before choosing any lift. Rank zero has no lower congruences. -/
theorem divisible_next (U : Finset V) (S : Finset A) (P : Finset A → Weights V)
    {k : ℕ} (hS : S.card = k+1)
    (prior : ∀ I ⊆ U, I.card < k → ∀ T ∈ S.powersetCard k,
      project U k (P T) I = subfaceSum P T I.card I) :
    Divisible U (k+1) k (subfaceSum P S k) := by
  intro I hi h
  rw [project_subfaceSum U S P h.le (prior I hi h),hS]
  exact dvd_mul_right ..

/-- The adjacent projection equation implies every lower projection equation
provided the existing records are compatible. Integer cancellation is valid
also at k=0, where only the adjacent equation is needed. -/
theorem all_projections_next (U : Finset V) (S : Finset A) (P : Finset A → Weights V)
    {k : ℕ} (hS : S.card = k+1) (z : Weights V)
    (prior : ∀ I ⊆ U, I.card < k → ∀ T ∈ S.powersetCard k,
      project U k (P T) I = subfaceSum P T I.card I)
    (filled : ∀ T ∈ U.powersetCard k, project U (k+1) z T = subfaceSum P S k T) :
    ∀ I ⊆ U, I.card < k+1 → project U (k+1) z I = subfaceSum P S I.card I := by
  intro I inc h
  by_cases eq : I.card = k
  · rw [eq]
    exact filled I (Finset.mem_powersetCard.mpr ⟨inc,eq⟩)
  have lt : I.card < k := by omega
  have hp := project_subfaceSum U S P lt.le (prior I inc lt)
  have same : project U k (project U (k+1) z) I = project U k (subfaceSum P S k) I :=
    Finset.sum_congr rfl fun T ht => filled T (Finset.mem_filter.mp ht).1
  rw [project_comp U _ _ z I lt.le,hp,hS] at same
  have pos : 0 < ((k+1-I.card).choose (k-I.card):ℤ) := by
    exact_mod_cast Nat.choose_pos (by omega : k-I.card ≤ k+1-I.card)
  exact mul_left_cancel₀ pos.ne' same

/-- Divisibility of the signed array attached to a candidate q-block follows
from the inclusive projection relations for its r-faces. -/
theorem divisible_piece (U : Finset V) (S : Finset A) (P : Finset A → Weights V) (r : ℕ)
    (prior : ∀ I ⊆ U, I.card < r → ∀ T ∈ S.powersetCard r,
      project U r (P T) I = subfaceSum P T I.card I) :
    Divisible U S.card r (subfaceSum P S r) := by
  intro I hi h
  rw [project_subfaceSum U S P h.le (prior I hi h)]
  exact dvd_mul_right ..

end DesignThresholds.Template.Signed
