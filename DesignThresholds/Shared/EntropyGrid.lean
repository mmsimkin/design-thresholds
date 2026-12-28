module

public import DesignThresholds.Shared.EntropyJensen
public import DesignThresholds.Shared.EntropyAverage

@[expose] public section

/-! Finite priority-grid entropy bound with the exceptional-candidate contribution
normalized by the exact number of priority assignments, slots and matchings. -/
noncomputable section
namespace DesignThresholds.Shared.Entropy

variable {I E V : Type*} [Fintype I] [DecidableEq I] [DecidableEq E] [DecidableEq V]

omit [Fintype I] in
/-- Fixed coverage and one distinguished vertex per edge force every matching to
occupy all the slots appearing anywhere in the support. -/
theorem occupied_support (F : Finset (Finset E)) (bd : E → Finset V) (slot : E → I)
    (vertex : I → V) (J : Finset V) (coverage : ∀ M ∈ F, covered bd M = J)
    (slot_mem : ∀ e ∈ F.biUnion id, vertex (slot e) ∈ bd e)
    (one_slot : ∀ e ∈ F.biUnion id, ∀ t ∈ F.biUnion id, vertex (slot e) ∈ bd t → slot t = slot e)
    {P : Finset E} (hp : P ∈ F) : P.image slot = (F.biUnion id).image slot := by
  apply Finset.Subset.antisymm (Finset.image_mono slot (fun e he => Finset.mem_biUnion.mpr ⟨P, hp, he⟩))
  intro i hi
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨M, hm, heM⟩ := Finset.mem_biUnion.mp he
  have hJ : vertex (slot e) ∈ covered bd M := (mem_covered bd).mpr ⟨e, heM, slot_mem e he⟩
  rw [coverage M hm, ← coverage P hp] at hJ
  obtain ⟨t, ht, hv⟩ := (mem_covered bd).mp hJ
  exact Finset.mem_image.mpr ⟨t, ht, one_slot e he t (Finset.mem_biUnion.mpr ⟨P, hp, ht⟩) hv⟩

private theorem normalize {r m u x L penalty : ℝ} (hr : 0 < r) (hL : 0 < L)
    {n d : ℕ} (hd : 0 < d) (hdn : d ≤ n) :
    m * (u * (x^(d-1) * L^(n-(d-1+1))) + r * penalty * L^(n-1)) =
      r * m * L^(n-1) * (u / r * (x/L)^(d-1) + penalty) := by
  have eq : L^(n-1) = L^(d-1) * L^(n-(d-1+1)) := by
    rw [← pow_add]
    congr 1
    omega
  rw [eq, div_pow]
  field_simp

/-- At each of L positive grid levels the mean number of available edges is at
most support-size/slot-count times ((j+1)/L)^(d−1), plus choose(d,2)c. The
right-hand side averages the log of these bounds. -/
theorem grid_bound {d c L : ℕ} (hd : 0 < d) (hdn : d ≤ Fintype.card I) (hL : 0 < L)
    (F : Finset (Finset E)) (live : F.Nonempty) (bd : E → Finset V)
    (slot : E → I) (vertex : I → V) (slots : Finset I) (sn : slots.Nonempty)
    (occupied : ∀ P ∈ F, P.image slot = slots) (J : Finset V)
    (matching : ∀ P ∈ F, Matching bd P) (coverage : ∀ M ∈ F, covered bd M = J)
    (uniform : ∀ e ∈ F.biUnion id, (bd e).card = d)
    (slot_mem : ∀ e ∈ F.biUnion id, vertex (slot e) ∈ bd e)
    (one_slot : ∀ e ∈ F.biUnion id, ∀ t ∈ F.biUnion id, vertex (slot e) ∈ bd t → slot t = slot e)
    (codeg : ∀ v w, v ≠ w →
      (Greedy.through bd (F.biUnion id) v ∩ Greedy.through bd (F.biUnion id) w).card ≤ c) :
    Real.log F.card ≤ slots.card * (∑ j : Fin L, Real.log
      ((F.biUnion id).card / (slots.card:ℝ) * (((j.val:ℝ) + 1)/L)^(d-1) + (d.choose 2:ℝ)*c)) / L := by
  classical
  let U := F.biUnion id
  have host (P : Finset E) (hp : P ∈ F) : P ⊆ U := fun _ he => Finset.mem_biUnion.mpr ⟨P, hp, he⟩
  have full (e : E) (he : e ∈ U) : slot e ∈ slots := by
    obtain ⟨P, hp, heP⟩ := Finset.mem_biUnion.mp he
    rw [← occupied P hp]
    exact Finset.mem_image_of_mem _ heP
  have uniq (P : Finset E) (hp : P ∈ F) : Set.InjOn slot (P : Set E) := by
    intro e he t ht eq
    exact matching P hp he ht (slot_mem e (host P hp he)) (eq ▸ slot_mem t (host P hp ht))
  apply priority_jensen_bound hL slots F live bd slot matching occupied uniq
  intro j
  let bound := U.card * ((j.val+1)^(d-1) * L^(Fintype.card I - (d-1+1))) +
          slots.card * (d.choose 2 * c) * L^(Fintype.card I - 1)
  have single (P : Finset E) (hp : P ∈ F) :
      ∑ i ∈ slots, ∑ π ∈ Finset.univ.filter (fun π : I → Fin L => π i = j),
        ((priorityCandidates F bd slot π P i).card : ℝ) ≤ bound := by
    have incl : U ∪ P = U := Finset.union_eq_left.mpr (host P hp)
    have cov (e : E) (he : e ∈ U) : bd e ⊆ covered bd P := by
      obtain ⟨Q, hQ, heQ⟩ := Finset.mem_biUnion.mp he
      rw [coverage P hp, ← coverage Q hQ]
      exact fun _ hv => (mem_covered bd).mpr ⟨e, heQ, hv⟩
    have h := total_assignments_le bd slot j vertex U P (matching P hp) (by rw [incl]; exact uniform) cov
      (by rw [incl]; exact slot_mem) (fun e he t ht => one_slot e he t (host P hp ht)) codeg
    have pcard : P.card = slots.card := (Finset.card_image_of_injOn (uniq P hp)).symm.trans
      (congrArg Finset.card (occupied P hp))
    rw [pcard] at h
    exact_mod_cast (fiber_sum_eq bd slot j F slots P full).le.trans h
  unfold fiberSum
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _P ∈ F, (bound:ℝ) := Finset.sum_le_sum single
    _ = _ := by
      simp only [bound, Finset.sum_const, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_one, fiberSize]
      exact normalize (Nat.cast_pos.mpr sn.card_pos) (Nat.cast_pos.mpr hL) hd hdn

/-- Form with the canonical occupied slots obtained from the support itself. -/
theorem fixed_cover_grid {d c L : ℕ} (hd : 0 < d) (hdn : d ≤ Fintype.card I) (hL : 0 < L)
    (F : Finset (Finset E)) (live : F.Nonempty) (bd : E → Finset V)
    (slot : E → I) (vertex : I → V) (slots : Finset I) (sn : slots.Nonempty)
    (support_slots : (F.biUnion id).image slot = slots) (J : Finset V)
    (matching : ∀ P ∈ F, Matching bd P) (coverage : ∀ M ∈ F, covered bd M = J)
    (uniform : ∀ e ∈ F.biUnion id, (bd e).card = d)
    (slot_mem : ∀ e ∈ F.biUnion id, vertex (slot e) ∈ bd e)
    (one_slot : ∀ e ∈ F.biUnion id, ∀ t ∈ F.biUnion id, vertex (slot e) ∈ bd t → slot t = slot e)
    (codeg : ∀ v w, v ≠ w →
      (Greedy.through bd (F.biUnion id) v ∩ Greedy.through bd (F.biUnion id) w).card ≤ c) :
    Real.log F.card ≤ slots.card * (∑ j : Fin L, Real.log
      ((F.biUnion id).card / (slots.card:ℝ) * (((j.val:ℝ) + 1)/L)^(d-1) + (d.choose 2:ℝ)*c)) / L :=
  grid_bound hd hdn hL F live bd slot vertex slots sn
    (fun _ hp => (occupied_support F bd slot vertex J coverage slot_mem one_slot hp).trans support_slots)
    J matching coverage uniform slot_mem one_slot codeg

end DesignThresholds.Shared.Entropy
