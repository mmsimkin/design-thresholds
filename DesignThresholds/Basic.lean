module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-! Design semantics. The ground type is finite. Faces and blocks are both finsets
of vertices, and a family of physical blocks has no repetitions. -/
namespace DesignThresholds

/-- Ordinary divisibility conditions, including the test at i = 0. -/
def Admissible (q r lam n : ℕ) : Prop :=
  ∀ i : ℕ, i < r → (q - i).choose (r - i) ∣ lam * (n - i).choose (r - i)

private theorem descFactorial_dvd_shift {m q k : ℕ} (t : ℕ) (hm : m ≤ q) (hk : k ≤ m) :
    m.descFactorial k ∣ (m + t*q.factorial).descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ,
      show m + t*q.factorial - k = (m-k) + t*q.factorial by omega]
    have hd : m-k ∣ q.factorial := Nat.dvd_factorial (by omega) (by omega)
    exact Nat.mul_dvd_mul (Nat.dvd_add (dvd_refl _) (dvd_mul_of_dvd_right hd _)) (ih (by omega))

/-- An explicit progression satisfying every level of the ordinary divisibility conditions. -/
theorem admissible_factorial_progression {q r : ℕ} (hr : r ≤ q) (lam t : ℕ) :
    Admissible q r lam (q + t*q.factorial) := by
  intro i hi
  have hd := descFactorial_dvd_shift (m := q-i) (k := r-i) t (Nat.sub_le _ _) (by omega)
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose] at hd
  rw [show q + t*q.factorial - i = q-i+t*q.factorial by omega]
  exact dvd_mul_of_dvd_right ((Nat.mul_dvd_mul_iff_left (Nat.factorial_pos _)).mp hd) _

/-- Ordinary sharpness is tested along an unbounded set of admissible orders. -/
theorem exists_admissible_ge {q r : ℕ} (hr : r ≤ q) (lam N : ℕ) :
    ∃ n ≥ N, Admissible q r lam n := by
  refine ⟨_, ?_, admissible_factorial_progression hr lam N⟩
  have h := Nat.le_mul_of_pos_right N (Nat.factorial_pos q)
  omega

/-- All k-subsets of an n-set. -/
def ordinary (n k : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard k

/-- All transversal k-subsets of q labelled parts, each of size n. -/
def partite (q n k : ℕ) : Finset (Finset (Fin q × Fin n)) :=
  ((Finset.univ : Finset (Fin q × Fin n)).powersetCard k).filter
    (fun t => (t.image Prod.fst).card = k)

@[simp] theorem mem_ordinary {n k : ℕ} {t : Finset (Fin n)} :
    t ∈ ordinary n k ↔ t.card = k := by
  simp [ordinary, Finset.mem_powersetCard]

@[simp] theorem mem_partite {q n k : ℕ} {t : Finset (Fin q × Fin n)} :
    t ∈ partite q n k ↔ t.card = k ∧ (t.image Prod.fst).card = k := by
  simp [partite, Finset.mem_powersetCard]

theorem card_ordinary (n k : ℕ) : (ordinary n k).card = n.choose k := by
  simp [ordinary, Finset.card_powersetCard]

variable {V : Type*} [DecidableEq V]

/-- Number of blocks through a face. -/
def degree (H : Finset (Finset V)) (e : Finset V) : ℕ :=
  (H.filter fun t => e ⊆ t).card

/-- H contains a set of distinct blocks covering every required face exactly lam times.
The block universe is fixed at sampling time. -/
def Solvable (F : Finset (Finset V)) (lam : ℕ) (H : Finset (Finset V)) : Prop :=
  ∃ Y ⊆ H, ∀ e ∈ F, degree Y e = lam

theorem degree_mono {H H' : Finset (Finset V)} (h : H ⊆ H') (e : Finset V) :
    degree H e ≤ degree H' e := by
  apply Finset.card_le_card
  intro t ht
  obtain ⟨ht, he⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨h ht, he⟩

theorem solvable_mono {H H' F : Finset (Finset V)} {lam : ℕ}
    (incl : H ⊆ H') (h : Solvable F lam H) : Solvable F lam H' := by
  obtain ⟨Y, hY, hcov⟩ := h
  exact ⟨Y, fun _ ht => incl (hY ht), hcov⟩

/-- The deterministic obstruction in both Theorem 1 and the hitting-time claim. -/
theorem min_degree_of_solvable {H F : Finset (Finset V)} {lam : ℕ}
    (h : Solvable F lam H) : ∀ e ∈ F, lam ≤ degree H e := by
  obtain ⟨Y, hY, hcov⟩ := h
  intro e he
  rw [← hcov e he]
  exact degree_mono hY e

theorem deficient_obstruction {H F : Finset (Finset V)} {lam : ℕ} {e : Finset V}
    (he : e ∈ F) (hl : degree H e < lam) : ¬ Solvable F lam H :=
  fun h => (Nat.not_le.mpr hl) (min_degree_of_solvable h e he)

end DesignThresholds
