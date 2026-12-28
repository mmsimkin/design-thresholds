module

public import DesignThresholds.Shared.EntropyCandidates
public import DesignThresholds.Shared.EntropyOrder

@[expose] public section

/-! Finite averages over independent priority assignments in the fixed-cover entropy bound. -/
noncomputable section
namespace DesignThresholds.Shared.Entropy

variable {V E I : Type*} [DecidableEq V] [DecidableEq E] [Fintype I] [DecidableEq I]
variable (bd : E → Finset V) (slot : E → I)

open Classical in
/-- Assignments giving the candidate's own slot priority j and passing the
necessary strict-priority availability test. -/
def assignments {L : ℕ} (j : Fin L) (M : Finset E) (e : E) : Finset (I → Fin L) :=
  Finset.univ.filter fun π => π (slot e) = j ∧ Available bd slot (fun i => (π i).val) M e

/-- Exact joint count of prescribed priority and availability for one nonexceptional edge. -/
theorem assignments_card {L : ℕ} (j : Fin L) (vertex : I → V)
    {host M : Finset E} {e : E} (he : e ∈ host) (hm : Matching bd M)
    (hn : e ∉ exceptional bd host M) (cover : bd e ⊆ covered bd M)
    (slot_mem : ∀ t ∈ host ∪ M, vertex (slot t) ∈ bd t)
    (one_slot : ∀ t ∈ M, vertex (slot e) ∈ bd t → slot t = slot e) :
    (assignments bd slot j M e).card =
      (j.val+1)^((bd e).card-1) * L^(Fintype.card I - ((bd e).card-1+1)) := by
  classical
  obtain ⟨B,_,hi,hcard,eq⟩ := availability_blockers bd slot vertex he hm hn cover slot_mem one_slot
  rw [← hcard, ← priority_count j (slot e) B hi]
  congr 1
  ext π
  simp only [assignments, Finset.mem_filter, Finset.mem_univ, true_and, eq]
  exact and_congr_right fun h => by rw [h]; rfl

omit [DecidableEq E] [DecidableEq V] in
/-- Dropping the availability test leaves all other slots free. -/
theorem assignments_card_le {L : ℕ} (j : Fin L) (M : Finset E) (e : E) :
    (assignments bd slot j M e).card ≤ L^(Fintype.card I - 1) := by
  classical
  have h := priority_count j (slot e) ∅ (Finset.notMem_empty _)
  simp only [Finset.notMem_empty, false_implies, implies_true, and_true, Finset.card_empty,
    pow_zero, one_mul, zero_add] at h
  rw [← h]
  apply Finset.card_le_card
  intro π hπ
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hπ).2.1⟩

/-- Sum over support edges at each edge's prescribed slot priority. Every
exception is charged once across all slots and the codegree penalty is explicit. -/
theorem total_assignments_le {L d c : ℕ} (j : Fin L) (vertex : I → V)
    (host M : Finset E) (hm : Matching bd M)
    (uniform : ∀ e ∈ host ∪ M, (bd e).card = d)
    (cover : ∀ e ∈ host, bd e ⊆ covered bd M)
    (slot_mem : ∀ t ∈ host ∪ M, vertex (slot t) ∈ bd t)
    (one_slot : ∀ e ∈ host, ∀ t ∈ M, vertex (slot e) ∈ bd t → slot t = slot e)
    (codeg : ∀ v w, v ≠ w → (Greedy.through bd host v ∩ Greedy.through bd host w).card ≤ c) :
    ∑ e ∈ host, (assignments bd slot j M e).card ≤
      host.card * ((j.val+1)^(d-1) * L^(Fintype.card I - (d-1+1))) +
        M.card * (d.choose 2 * c) * L^(Fintype.card I - 1) := by
  classical
  let X := exceptional bd host M
  have sub : X ⊆ host := Finset.filter_subset _ _
  have eq (e : E) (he : e ∈ host \ X) :
      (assignments bd slot j M e).card = (j.val+1)^(d-1)*L^(Fintype.card I-(d-1+1)) := by
    obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp he
    rw [assignments_card bd slot j vertex he hm hn (cover e he) slot_mem (one_slot e he),
      uniform e (Finset.mem_union_left _ he)]
  rw [← Finset.sum_sdiff sub, Finset.sum_congr rfl eq, Finset.sum_const, nsmul_eq_mul]
  apply Nat.add_le_add
  · exact Nat.mul_le_mul_right _ (Finset.card_le_card Finset.sdiff_subset)
  · calc
      _ ≤ ∑ _e ∈ X, L^(Fintype.card I - 1) :=
        Finset.sum_le_sum fun e _ => assignments_card_le bd slot j M e
      _ = X.card * L^(Fintype.card I - 1) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (exceptional_count bd
        (fun t ht => uniform t (Finset.mem_union_right _ ht)) codeg)

/-- Double count a slot-priority fiber by support edge. The outer sum over
occupied slots therefore introduces no further multiplicity. -/
theorem fiber_sum_eq {L : ℕ} (j : Fin L) (F : Finset (Finset E))
    (slots : Finset I) (P : Finset E) (full : ∀ e ∈ F.biUnion id, slot e ∈ slots) :
    ∑ i ∈ slots, ∑ π ∈ Finset.univ.filter (fun π : I → Fin L => π i = j),
      (priorityCandidates F bd slot π P i).card =
    ∑ e ∈ F.biUnion id, (assignments bd slot j P e).card := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to full (fun e => (assignments bd slot j P e).card)]
  apply Finset.sum_congr rfl
  intro i _
  let A := (F.biUnion id).filter fun e => slot e = i
  let T := Finset.univ.filter (fun π : I → Fin L => π i = j)
  let hit (π : I → Fin L) (e : E) := Available bd slot (fun x => (π x).val) P e
  have hrow (π : I → Fin L) : priorityCandidates F bd slot π P i = A.filter (hit π) := by
    ext e
    conv_rhs => rw [Finset.mem_filter]
    simp only [priorityCandidates, A, Finset.mem_filter, and_assoc, hit, Available, Fin.lt_def]
  have hcol (e : E) (he : e ∈ A) : assignments bd slot j P e = T.filter (fun π => hit π e) := by
    ext π
    simp only [assignments, T, hit, Finset.mem_filter, Finset.mem_univ, true_and,
      (Finset.mem_filter.mp he).2]
  change ∑ π ∈ T, _ = ∑ e ∈ A, _
  calc
    _ = ∑ π ∈ T, ∑ e ∈ A, if hit π e then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro π _
      rw [hrow, Finset.card_filter]
    _ = ∑ e ∈ A, ∑ π ∈ T, if hit π e then 1 else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e he
      rw [hcol e he, Finset.card_filter]

end DesignThresholds.Shared.Entropy
