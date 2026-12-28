module

public import DesignThresholds.Shared.GreedyCount

@[expose] public section

/-! The surviving host, vertices and slots after greedy picks in §5. -/

namespace DesignThresholds.Shared.Greedy

variable {E V : Type*} [DecidableEq E] [DecidableEq V] (bd : E → Finset V)

/-- This applies both to the ambient vertex set and to its distinguished slots. -/
def liveVertices (U : Finset V) (l : List E) : Finset V := U \ covered bd l.toFinset

theorem remaining_eq_avoiding (H : Finset E) (l : List E) :
    remaining bd H l = H.filter (fun f => Disjoint (bd f) (covered bd l.toFinset)) := by
  induction l generalizing H with
  | nil => simp [remaining, covered]
  | cons e l ih =>
    rw [remaining, ih]
    ext f
    rw [Finset.mem_filter, afterPick, Finset.mem_filter, Finset.mem_filter]
    simp [covered, Finset.biUnion_insert, and_assoc]

theorem remaining_subset (H : Finset E) (l : List E) : remaining bd H l ⊆ H := by
  rw [remaining_eq_avoiding]
  exact Finset.filter_subset _ _

omit [DecidableEq E] in
theorem legal_take {H : Finset E} {l : List E} (h : legal bd H l) (j : ℕ) :
    legal bd H (l.take j) := by
  induction j generalizing H l with
  | zero => simp [legal]
  | succ j ih =>
    cases l with
    | nil => trivial
    | cons e l => exact ⟨h.1, ih h.2⟩

theorem remaining_boundary_live {H : Finset E} {U : Finset V} (l : List E)
    (inside : ∀ e ∈ H, bd e ⊆ U) {f : E} (hf : f ∈ remaining bd H l) :
    bd f ⊆ liveVertices bd U l := by
  rw [remaining_eq_avoiding] at hf
  obtain ⟨ht, hdis⟩ := Finset.mem_filter.mp hf
  intro v hv
  exact Finset.mem_sdiff.mpr ⟨inside f ht hv, Finset.disjoint_left.mp hdis hv⟩

/-- Each surviving edge sees exactly the same distinguished slots as before. -/
theorem remaining_oneSlot {H : Finset E} {U : Finset V} (l : List E)
    (oneSlot : ∀ f ∈ H, (U.filter (· ∈ bd f)).card = 1)
    {f : E} (hf : f ∈ remaining bd H l) :
    ((liveVertices bd U l).filter (· ∈ bd f)).card = 1 := by
  rw [remaining_eq_avoiding] at hf
  obtain ⟨ht, hdis⟩ := Finset.mem_filter.mp hf
  have eq : (liveVertices bd U l).filter (· ∈ bd f) = U.filter (· ∈ bd f) := by
    ext v
    simp only [liveVertices, Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,Finset.disjoint_left.mp hdis h.2⟩,h.2⟩⟩
  rw [eq, oneSlot f ht]

theorem remaining_uniform {H : Finset E} {d : ℕ} (l : List E)
    (uniform : ∀ f ∈ H, (bd f).card = d) {f : E} (hf : f ∈ remaining bd H l) :
    (bd f).card = d := uniform f (remaining_subset bd H l hf)

theorem remaining_codegree_le {H : Finset E} (l : List E) (x y : V) :
    (through bd (remaining bd H l) x ∩ through bd (remaining bd H l) y).card ≤
      (through bd H x ∩ through bd H y).card := by
  have inc (v : V) : through bd (remaining bd H l) v ⊆ through bd H v :=
    Finset.filter_subset_filter _ (remaining_subset bd H l)
  exact Finset.card_le_card (Finset.inter_subset_inter (inc x) (inc y))

/-- Each legal pick uses one new slot, even when the history stops early. -/
theorem covered_slots_card {H : Finset E} {U : Finset V} {l : List E} (h : legal bd H l)
    (oneSlot : ∀ f ∈ H, (U.filter (· ∈ bd f)).card = 1) :
    (U ∩ covered bd l.toFinset).card = l.length := by
  have occupied (f : E) (hf : f ∈ H) : (bd f).Nonempty := by
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (by rw [oneSlot f hf]; decide :
      0 < (U.filter (· ∈ bd f)).card)
    exact ⟨v, (Finset.mem_filter.mp hv).2⟩
  obtain ⟨hsub, hn, hm⟩ := legal_matching bd h occupied
  have dis : (l.toFinset : Set E).PairwiseDisjoint (fun f => U ∩ bd f) := by
    intro e he f hf hne
    exact Finset.disjoint_left.mpr fun _ hev hfv =>
      hne (hm he hf (Finset.mem_inter.mp hev).2 (Finset.mem_inter.mp hfv).2)
  rw [covered, Finset.inter_biUnion, Finset.card_biUnion dis]
  calc
    _ = l.toFinset.card * 1 := Finset.sum_const_nat fun f hf => by
      rw [show U ∩ bd f = U.filter (· ∈ bd f) by ext v; simp, oneSlot f (hsub hf)]
    _ = l.length := by rw [Nat.mul_one, List.toFinset_card_of_nodup hn]

theorem live_slots_card {H : Finset E} {U : Finset V} {l : List E} (h : legal bd H l)
    (oneSlot : ∀ f ∈ H, (U.filter (· ∈ bd f)).card = 1) :
    (liveVertices bd U l).card = U.card - l.length := by
  rw [liveVertices, ← Finset.sdiff_inter_self_left U, Finset.card_sdiff_of_subset Finset.inter_subset_left,
    covered_slots_card bd h oneSlot]

/-- Lower branching bound in the real scale of the degree trajectory. -/
theorem remaining_card_lower {H : Finset E} {U : Finset V} {l : List E} (h : legal bd H l)
    (oneSlot : ∀ f ∈ H, (U.filter (· ∈ bd f)).card = 1) {lo : ℝ}
    (degrees : ∀ v ∈ liveVertices bd U l, lo ≤ (through bd (remaining bd H l) v).card) :
    (U.card - l.length : ℕ) * lo ≤ (remaining bd H l).card := by
  have hs := Finset.sum_le_sum degrees
  rw [Finset.sum_const, nsmul_eq_mul, live_slots_card bd h oneSlot,
    ← Nat.cast_sum, ← card_eq_slot_sum bd _ _ (fun _ hf => remaining_oneSlot bd l oneSlot hf)] at hs
  exact hs

end DesignThresholds.Shared.Greedy
