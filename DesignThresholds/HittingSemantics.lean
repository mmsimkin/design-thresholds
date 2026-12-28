module

public import DesignThresholds.Process
public import DesignThresholds.PartiteStars

@[expose] public section

/-! Endpoint and first-time semantics for the random ordering in Appendix B. -/
namespace DesignThresholds.Process
variable {V : Type*} [DecidableEq V]

/-- Uniform rank assignments exist for every finite block set, including the empty set. -/
theorem orders_nonempty (Q : Finset (Finset V)) :
    (Finset.univ : Finset (↥Q ≃ Fin Q.card)).Nonempty :=
  ⟨(Fintype.equivFinOfCardEq (by simp)), Finset.mem_univ _⟩

theorem initial_mono (Q : Finset (Finset V)) (order : ↥Q ≃ Fin Q.card) {k l : ℕ}
    (h : k ≤ l) : initial Q order k ⊆ initial Q order l := by
  intro t ht
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨hb, hk⟩ := Finset.mem_filter.mp hb
  exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, lt_of_lt_of_le hk h⟩, rfl⟩

theorem initial_full (Q : Finset (Finset V)) (order : ↥Q ≃ Fin Q.card) :
    initial Q order Q.card = Q := by
  ext t
  constructor
  · intro ht
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ht
    exact b.prop
  · intro ht
    exact Finset.mem_image.mpr ⟨⟨t,ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach .., (order ⟨t,ht⟩).isLt⟩, rfl⟩

/-- On a host attaining minimum degree, the every-prefix specification is exactly
the existence of a common first index for the two increasing properties. -/
theorem good_iff_common_first {Q F : Finset (Finset V)} {lam : ℕ} (ord : ↥Q ≃ Fin Q.card)
    (hfull : ∀ e ∈ F, lam ≤ degree Q e) :
    Good Q F lam ord ↔ ∃ k ≤ Q.card, ∀ t ≤ Q.card,
      ((∀ e ∈ F, lam ≤ degree (initial Q ord t) e) ↔ k ≤ t) ∧
      (Solvable F lam (initial Q ord t) ↔ k ≤ t) := by
  classical
  let event := fun t => ∀ e ∈ F, lam ≤ degree (initial Q ord t) e
  have hend : event Q.card := by simpa [event, initial_full] using hfull
  have hex : ∃ k, event k := ⟨_, hend⟩
  constructor
  · intro h
    refine ⟨Nat.find hex, Nat.find_min' hex hend, ?_⟩
    intro t ht
    have hiff : event t ↔ Nat.find hex ≤ t := ⟨Nat.find_min' hex, fun hk e he =>
      (Nat.find_spec hex e he).trans (degree_mono (initial_mono Q ord hk) e)⟩
    exact ⟨hiff, (iff_at_each_prefix h t ht).trans hiff⟩
  · rintro ⟨k, _, hk⟩ t ht hm
    exact (hk t ht).2.mpr ((hk t ht).1.mp hm)

/-- Eventually the full host attains the required degree in both settings. -/
theorem eventually_full_degree {q r : ℕ} (hrq : r < q) (lam : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N,
      (∀ e ∈ ordinary n r, lam ≤ degree (ordinary n q) e) ∧
      (∀ e ∈ partite q n r, lam ≤ degree (partite q n q) e) := by
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (show q-r ≠ 0 by omega)
  refine ⟨q+lam+1, ?_⟩
  intro n hn
  constructor
  · intro e he
    change lam ≤ (star (ordinary n q) e).card
    have hc := mem_ordinary.mp he
    rw [card_ordinary_star _ (by omega), hc, hs]
    have aux (k : ℕ) : lam ≤ (lam+k+1).choose (k+1) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.choose_succ_succ]
        exact (by simpa only [Nat.add_assoc] using ih : lam ≤ (lam+(k+1)).choose (k+1)).trans (Nat.le_add_right ..)
    exact (aux s).trans (Nat.choose_le_choose (s+1) (by omega))
  · intro e he
    change lam ≤ (star (partite q n q) e).card
    rw [card_partite_face_star he, hs, pow_succ]
    exact (show lam ≤ n by omega).trans (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _))

end DesignThresholds.Process
