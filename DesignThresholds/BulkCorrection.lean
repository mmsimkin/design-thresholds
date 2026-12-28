module

public import RefinedAbsorption.Boost
public import DesignThresholds.Isolation

@[expose] public section

/-! Averaging the public RefinedAbsorption clique gadget on host-restricted
pools with arbitrary real residuals. The local adaptations use permitted
physical blocks and a potentially different gadget pool for each root. -/
noncomputable section
open Classical
namespace DesignThresholds.Bulk.Fractional
open RefinedAbsorption Finset

def adjustment {n : ℕ} (q r : ℕ) (E : Finset (Finset (Fin n)))
    (G : Finset (Fin n) → Finset (Finset (Fin n))) (err : Finset (Fin n) → ℝ) (Q : Finset (Fin n)) :=
  ∑ e ∈ E, ∑ W ∈ G e, err e/(G e).card*(if Q⊆e∪W then gadgetWeight q r (Q∩e).card else 0)

/-- Exact real correction of every specified rooted marginal. -/
theorem adjustment_row {n q r : ℕ} (hrq : r ≤ q) (E H : Finset (Finset (Fin n)))
    (G : Finset (Fin n) → Finset (Finset (Fin n))) (err : Finset (Fin n) → ℝ)
    (ranks : E ⊆ ordinary n r) (blocks : H ⊆ ordinary n q)
    (legal : ∀ e ∈ E, ∀ W ∈ G e,W ∈ (univ \ e).powersetCard q ∧ (e∪W).powersetCard q ⊆ H)
    {f : Finset (Fin n)} (hf : f ∈ E) (haveG : (G f).Nonempty) :
    ∑ Q ∈ star H f, adjustment q r E G err Q = err f := by
  classical
  have key (e) (he : e∈E) (W) (hw : W∈G e) :
      ∑ Q ∈ star H f,(if Q⊆e∪W then gadgetWeight q r (Q∩e).card else 0) = if f=e then 1 else 0 := by
    obtain ⟨w,clique⟩ := legal e he W hw
    obtain ⟨outside,wq⟩ := mem_powersetCard.mp w
    rw [← sum_filter]
    have row : (star H f).filter (· ⊆ e ∪ W) = ((e∪W).powersetCard q).filter (f⊆·) := by
      ext Q
      simp only [star,mem_filter,mem_powersetCard]
      exact ⟨fun h => ⟨⟨h.2,mem_ordinary.mp (blocks h.1.1)⟩,h.1.2⟩,
        fun h => ⟨⟨clique (mem_powersetCard.mpr h.1),h.2⟩,h.1.1⟩⟩
    rw [row]
    by_cases sub : f⊆e∪W
    · exact gadget_sum hrq (disjoint_of_subset_right outside disjoint_sdiff) (mem_ordinary.mp (ranks he))
        wq sub (mem_ordinary.mp (ranks hf))
    · have ne : f≠e := fun h => sub (h ▸ subset_union_left)
      rw [ite_eq_right ne]
      apply sum_eq_zero
      exact fun Q hQ => (sub ((mem_filter.mp hQ).2.trans (mem_powersetCard.mp (mem_filter.mp hQ).1).1)).elim
  unfold adjustment
  rw [sum_comm,sum_congr rfl fun e he => (sum_comm.trans (sum_congr rfl fun W hW => by rw [← mul_sum,key e he W hW]))]
  rw [sum_eq_single f]
  · simp only [if_true,mul_one,sum_const,nsmul_eq_mul]
    field_simp [Nat.cast_ne_zero.mpr haveG.card_ne_zero]
  · intro e _ ne
    exact sum_eq_zero (fun W _ => by rw [ite_eq_right ne.symm,mul_zero])
  · exact fun h => (h hf).elim

/-- The bound uses the upstream count of physical root/gadget pairs containing
a fixed block. No factor counting all potential roots is lost. -/
theorem adjustment_bound {n q r : ℕ} (E : Finset (Finset (Fin n)))
    (G : Finset (Fin n) → Finset (Finset (Fin n))) (err : Finset (Fin n) → ℝ)
    (ranks : E ⊆ ordinary n r) (pool : ∀ e ∈ E,G e ⊆ (univ \ e).powersetCard q)
    {c : ℝ} (cp : 0 ≤ c) (cap : ∀ e ∈ E, |err e/(G e).card| ≤ c) {Q : Finset (Fin n)} (qc : Q.card=q) :
    |adjustment q r E G err Q| ≤ c*gadgetBound q r*((2:ℝ)^(q+r)*(n:ℝ)^r) := by
  classical
  have pairs := card_pairs_le qc E ranks
  have h : ∑ e ∈ E, ((G e).filter (fun W => Q⊆e∪W)).card ≤ 2^(q+r)*n^r := by
    exact (sum_le_sum (fun e he => card_le_card (filter_subset_filter _ (pool e he)))).trans pairs
  unfold adjustment
  apply ((abs_sum_le_sum_abs ..).trans (sum_le_sum (fun e _ => abs_sum_le_sum_abs ..))).trans
  calc ∑ e ∈ E, ∑ W ∈ G e, |err e/(G e).card*(if Q⊆e∪W then gadgetWeight q r (Q∩e).card else 0)| ≤
      ∑ e ∈ E, ∑ W ∈ G e,c*gadgetBound q r*(if Q⊆e∪W then 1 else 0) := by
         apply sum_le_sum; intro e he
         apply sum_le_sum; intro W _
         rw [abs_mul]; split_ifs
         · rw [mul_one]; exact mul_le_mul (cap e he) (abs_gadgetWeight_le ..) (abs_nonneg _) cp
         · simp
       _ = c*gadgetBound q r*∑ e ∈ E,(((G e).filter (fun W => Q⊆e∪W)).card:ℝ) := by
         rw [mul_sum]; apply sum_congr rfl; intro e _; rw [← mul_sum,sum_boole]
       _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast h) (mul_nonneg cp (gadgetBound_nonneg ..))

end DesignThresholds.Bulk.Fractional
