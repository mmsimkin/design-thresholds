module

public import DesignThresholds.Basic
public import DesignThresholds.Bernoulli
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Exact star probabilities and a finite second-moment obstruction for Theorem 1. -/
noncomputable section
namespace DesignThresholds

variable {V : Type*} [DecidableEq V]

/-- The physical blocks of the host universe through a prescribed set of vertices. -/
def star (Q : Finset (Finset V)) (e : Finset V) := Q.filter (e ⊆ ·)

theorem star_inter (Q : Finset (Finset V)) (e f : Finset V) :
    star Q e ∩ star Q f = star Q (e ∪ f) := by
  ext b
  simp [star, Finset.union_subset_iff, and_assoc, and_left_comm]

theorem degree_zero_iff_disjoint_star {Q H : Finset (Finset V)} (hH : H ⊆ Q) (e : Finset V) :
    degree H e = 0 ↔ Disjoint H (star Q e) := by
  simp only [degree, Finset.card_eq_zero, Finset.disjoint_left, star, Finset.mem_filter]
  constructor
  · intro h b hb hbe
    have : b ∈ H.filter (e ⊆ ·) := Finset.mem_filter.mpr ⟨hb, hbe.2⟩
    simp [h] at this
  · intro h
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro b hb
    obtain ⟨hb, hbe⟩ := Finset.mem_filter.mp hb
    exact h hb ⟨hH hb, hbe⟩

namespace Bernoulli

theorem prob_congr {E : Type*} [DecidableEq E] {Q : Finset E} (p : ℝ)
    {A B : Finset E → Prop} (hab : ∀ H ⊆ Q, A H ↔ B H) : prob Q p A = prob Q p B := by
  classical
  unfold prob
  congr 1
  ext H
  simp only [Finset.mem_filter, Finset.mem_powerset]
  exact and_congr_right (hab H)

end Bernoulli

theorem prob_isolated (Q : Finset (Finset V)) (p : ℝ) (e : Finset V) :
    Bernoulli.prob Q p (fun H => degree H e = 0) = (1-p) ^ (star Q e).card := by
  rw [Bernoulli.prob_congr p (fun H hH => degree_zero_iff_disjoint_star hH e)]
  exact Bernoulli.prob_avoid p (Finset.filter_subset _ _)

theorem prob_two_isolated (Q : Finset (Finset V)) (p : ℝ) (e f : Finset V) :
    Bernoulli.prob Q p (fun H => degree H e = 0 ∧ degree H f = 0) =
      (1-p) ^ ((star Q e).card + (star Q f).card - (star Q (e ∪ f)).card) := by
  have hcard := Finset.card_union_add_card_inter (star Q e) (star Q f)
  rw [star_inter] at hcard
  rw [show (star Q e).card + (star Q f).card - (star Q (e ∪ f)).card =
    (star Q e ∪ star Q f).card by omega]
  rw [← Bernoulli.prob_avoid p (Finset.union_subset (Finset.filter_subset _ Q)
    (Finset.filter_subset _ Q) : star Q e ∪ star Q f ⊆ Q)]
  apply Bernoulli.prob_congr
  intro H hH
  simp [degree_zero_iff_disjoint_star hH, Finset.disjoint_union_right]

/-- Count fixed-size supersets inside a specified finite vertex set. -/
theorem card_star_powersetCard (U e : Finset V) {q : ℕ} (hU : e ⊆ U) (hq : e.card ≤ q) :
    (star (U.powersetCard q) e).card = (U.card - e.card).choose (q - e.card) := by
  have hcard := Finset.card_sdiff_of_subset hU
  rw [← hcard, ← Finset.card_powersetCard]
  apply Finset.card_bij' (fun t _ => t \ e) (fun b _ => e ∪ b)
  · intro t ht
    obtain ⟨ht, he⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_powersetCard.mpr ⟨fun _ hx => Finset.mem_sdiff.mpr
      ⟨(Finset.mem_powersetCard.mp ht).1 (Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩, by
        rw [Finset.card_sdiff_of_subset he, (Finset.mem_powersetCard.mp ht).2]⟩
  · intro b hb
    obtain ⟨hb, hc⟩ := Finset.mem_powersetCard.mp hb
    have hd : Disjoint e b := Finset.disjoint_left.mpr (fun _ he hx =>
      (Finset.mem_sdiff.mp (hb hx)).2 he)
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.union_subset hU
      (fun _ hx => (Finset.mem_sdiff.mp (hb hx)).1), by
        rw [Finset.card_union_of_disjoint hd, hc]; omega⟩, Finset.subset_union_left⟩
  · intro t ht
    exact Finset.union_sdiff_of_subset (Finset.mem_filter.mp ht).2
  · intro b hb
    apply Finset.union_sdiff_cancel_left
    exact Finset.disjoint_left.mpr (fun _ he hx =>
      (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hb).1 hx)).2 he)

/-- Ordinary face degrees, including the case of equal face and block size. -/
theorem card_ordinary_star {n q : ℕ} (e : Finset (Fin n)) (hq : e.card ≤ q) :
    (star (ordinary n q) e).card = (n-e.card).choose (q-e.card) := by
  simpa only [ordinary, Finset.card_univ, Fintype.card_fin] using
    card_star_powersetCard Finset.univ e (Finset.subset_univ _) hq

end DesignThresholds
