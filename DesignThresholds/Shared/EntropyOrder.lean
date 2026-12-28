module

public import DesignThresholds.Shared.EntropyReveal

@[expose] public section

/-! For any priority assignment, reveal slots in decreasing priority. Relaxing all
tie constraints leaves the necessary candidate test used in §5. -/
noncomputable section
namespace DesignThresholds.Shared.Entropy

variable {I α E V : Type*} [DecidableEq I] [LinearOrder α] [DecidableEq E] [DecidableEq V]

/-- Candidates through slot i that meet no matching edge of strictly higher priority.
Equal-priority matching edges are allowed in this upper estimate. -/
def priorityCandidates (F : Finset (Finset E)) (bd : E → Finset V) (slot : E → I)
    (π : I → α) (P : Finset E) (i : I) : Finset E :=
  (F.biUnion id).filter (fun e => slot e = i ∧
    ∀ t ∈ P, π (slot e) < π (slot t) → Disjoint (bd e) (bd t))

/-- A decreasing ordering allowing ties, with each slot appearing exactly once. -/
def priorityOrder (slots : Finset I) (π : I → α) : List I :=
  slots.toList.mergeSort (fun i j => decide (π j ≤ π i))

theorem priorityOrder_spec (slots : Finset I) (π : I → α) :
    (priorityOrder slots π).Nodup ∧ (priorityOrder slots π).toFinset = slots ∧
      (priorityOrder slots π).Pairwise (fun i j => π j ≤ π i) := by
  let leq := fun i j => decide (π j ≤ π i)
  have perm := List.mergeSort_perm slots.toList leq
  refine ⟨perm.nodup_iff.mpr slots.nodup_toList,
    (List.toFinset_eq_of_perm _ _ perm).trans slots.toList_toFinset, ?_⟩
  have trans : ∀ a b c, leq a b = true → leq b c = true → leq a c = true := by
    simp only [leq, decide_eq_true_eq]
    exact fun _ _ _ hab hbc => hbc.trans hab
  have total : ∀ a b, (leq a b || leq b a) = true := by
    intro a b
    simp [leq, le_total]
  simpa only [leq, decide_eq_true_eq, priorityOrder] using List.pairwise_mergeSort trans total slots.toList

omit [DecidableEq E] in
/-- If the remaining order is decreasing, every strictly higher priority slot
belonging to the matching must already have been revealed. -/
theorem higher_seen (slot : E → I) (π : I → α) (P : Finset E)
    (seen : Finset I) (i : I) (rest : List I)
    (pool : P.image slot ⊆ seen ∪ (i::rest).toFinset)
    (sorted : (i::rest).Pairwise (fun x y => π y ≤ π x))
    {t : E} (ht : t ∈ P) (higher : π i < π (slot t)) : slot t ∈ seen := by
  rcases Finset.mem_union.mp (pool (Finset.mem_image_of_mem slot ht)) with done | later
  · exact done
  · rcases List.mem_cons.mp (List.mem_toFinset.mp later) with eq | mem
    · exact False.elim ((ne_of_lt higher) (congrArg π eq.symm))
    · exact False.elim ((not_le_of_gt higher) ((List.pairwise_cons.mp sorted).1 _ mem))

private theorem log_reveal_le (F : Finset (Finset E)) (bd : E → Finset V) (slot : E → I) (π : I → α)
    (P : Finset E) (hp : P ∈ F) (matchP : Matching bd P) (seen : Finset I) (order : List I)
    (nd : order.Nodup) (fresh : ∀ i ∈ order, i ∉ seen)
    (common : P.image slot = seen ∪ order.toFinset) (sorted : order.Pairwise (fun i j => π j ≤ π i)) :
    revealSum (fun J i => Real.log (available F bd slot P J i).card) seen order ≤
      ∑ i ∈ order.toFinset, Real.log (priorityCandidates F bd slot π P i).card := by
  induction order generalizing seen with
  | nil => simp [revealSum]
  | cons i rest ih =>
    have ni := List.nodup_cons.mp nd
    have fin : i ∉ rest.toFinset := by simpa using ni.1
    rw [List.toFinset_cons, Finset.sum_insert fin, revealSum]
    apply add_le_add
    · have hi : i ∈ P.image slot := common.symm ▸ Finset.mem_union_right _ (List.mem_toFinset.mpr List.mem_cons_self)
      obtain ⟨e, he, hs⟩ := Finset.mem_image.mp hi
      have pos : (available F bd slot P seen i).Nonempty := by
        refine ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨P, hp, he⟩, hs, ?_⟩⟩
        intro t ht before
        apply Finset.disjoint_left.mpr
        intro v hv hw
        have eq := matchP he ht hv hw
        exact fresh i List.mem_cons_self (hs ▸ eq ▸ before)
      have sub : available F bd slot P seen i ⊆ priorityCandidates F bd slot π P i := by
        intro x hx
        obtain ⟨hhost, atSlot, disj⟩ := Finset.mem_filter.mp hx
        refine Finset.mem_filter.mpr ⟨hhost, atSlot, fun t ht high => ?_⟩
        exact disj t ht (higher_seen slot π P seen i rest common.subset sorted ht (atSlot ▸ high))
      exact Real.log_le_log (Nat.cast_pos.mpr pos.card_pos) (Nat.cast_le.mpr (Finset.card_le_card sub))
    · apply ih (insert i seen) ni.2 _ _ (List.pairwise_cons.mp sorted).2
      · intro j hj hmem
        rcases Finset.mem_insert.mp hmem with heq | old
        · exact ni.1 (heq ▸ hj)
        · exact fresh j (List.mem_cons_of_mem i hj) old
      · simpa [Finset.insert_union, Finset.union_insert] using common

/-- Pointwise in the priority assignment, the entropy of the uniform packing is
bounded by its average sum of logarithms of tie-relaxed support counts. -/
theorem priority_reveal (F : Finset (Finset E)) (live : F.Nonempty) (bd : E → Finset V)
    (slot : E → I) (slots : Finset I) (π : I → α) (matching : ∀ P ∈ F, Matching bd P)
    (occupied : ∀ P ∈ F, P.image slot = slots) (uniq : ∀ P ∈ F, Set.InjOn slot (P : Set E)) :
    Real.log F.card ≤ (∑ i ∈ slots, ∑ P ∈ F, Real.log (priorityCandidates F bd slot π P i).card) /
      F.card := by
  obtain ⟨nd, allSlots, sorted⟩ := priorityOrder_spec slots π
  apply (matching_reveal F live bd slot (priorityOrder slots π) nd matching
    (fun P hP => (occupied P hP).trans allSlots.symm) uniq).trans
  rw [Finset.sum_comm (s := slots)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro P hP
  have h := log_reveal_le F bd slot π P hP (matching P hP) ∅ (priorityOrder slots π) nd
    (by simp) (by simpa [allSlots] using occupied P hP) sorted
  simpa [allSlots] using h

end DesignThresholds.Shared.Entropy
