module

public import DesignThresholds.Shared.Extraction
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-! One step of the greedy matching process at the beginning of Lemma 6.
H denotes the available physical edges. The charge to a vertex is zero on its removal step. -/
namespace DesignThresholds.Shared.Greedy
variable {E V : Type*} [DecidableEq E] [DecidableEq V] (bd : E → Finset V)

def through (H : Finset E) (v : V) := H.filter (v ∈ bd ·)

def killers (H : Finset E) (v : V) (f : E) :=
  H.filter fun t => v ∉ bd t ∧ ¬ Disjoint (bd f) (bd t)

def loss (H : Finset E) (v : V) (t : E) :=
  ((through bd H v).filter (fun f => v ∉ bd t ∧ ¬ Disjoint (bd f) (bd t))).card

private def exclusive (H : Finset E) (f : E) (u : V) :=
  (through bd H u).filter fun t => ∀ w ∈ (bd f).erase u, w ∉ bd t

private theorem exclusive_bound (H : Finset E) (f : E) {u : V} (hu : u ∈ bd f) {c : ℕ}
    (codeg : ∀ v w, v ≠ w → (through bd H v ∩ through bd H w).card ≤ c) :
    (through bd H u).card ≤ (exclusive bd H f u).card + ((bd f).card-1)*c := by
  let bad := ((bd f).erase u).biUnion fun w => through bd H u ∩ through bd H w
  have h : through bd H u ⊆ exclusive bd H f u ∪ bad := by
    intro t ht
    by_cases hp : ∀ w ∈ (bd f).erase u, w ∉ bd t
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, hp⟩)
    · push Not at hp
      obtain ⟨w, hw, hwt⟩ := hp
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hw,
        Finset.mem_inter.mpr ⟨ht, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1, hwt⟩⟩⟩)
  have hb : bad.card ≤ ((bd f).card-1)*c := by
    calc
      _ ≤ ((bd f).erase u).card*c := Finset.card_biUnion_le_card_mul _ _ _
        (fun w hw => codeg u w (Finset.mem_erase.mp hw).1.symm)
      _ = _ := by rw [Finset.card_erase_of_mem hu]
  exact (Finset.card_le_card h).trans ((Finset.card_union_le ..).trans (Nat.add_le_add_left hb _))

/-- Count the choices killing one edge through v while avoiding v. -/
theorem killers_bounds {H : Finset E} {v : V} {f : E} (hv : v ∈ bd f) {c lo hi : ℕ}
    (codeg : ∀ x y, x ≠ y → (through bd H x ∩ through bd H y).card ≤ c)
    (degrees : ∀ u ∈ (bd f).erase v, lo ≤ (through bd H u).card ∧ (through bd H u).card ≤ hi) :
    let k := (bd f).card-1
    k*lo ≤ (killers bd H v f).card + k*(k*c) ∧ (killers bd H v f).card ≤ k*hi := by
  classical
  let B := (bd f).erase v
  have hB : B.card = (bd f).card-1 := Finset.card_erase_of_mem hv
  have pairwise : (B : Set V).PairwiseDisjoint (exclusive bd H f) := by
    intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro t ht₁ ht₂
    exact (Finset.mem_filter.mp ht₁).2 y (Finset.mem_erase.mpr ⟨hxy.symm, (Finset.mem_erase.mp hy).2⟩)
      (Finset.mem_filter.mp (Finset.mem_filter.mp ht₂).1).2
  have hprivate : B.biUnion (exclusive bd H f) ⊆ killers bd H v f := by
    intro t ht
    obtain ⟨x, hx, ht⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨hth, havoid⟩ := Finset.mem_filter.mp ht
    obtain ⟨htH, hxt⟩ := Finset.mem_filter.mp hth
    obtain ⟨hxv, hxf⟩ := Finset.mem_erase.mp hx
    exact Finset.mem_filter.mpr ⟨htH, havoid v (Finset.mem_erase.mpr ⟨hxv.symm, hv⟩),
      fun hd => Finset.disjoint_left.mp hd hxf hxt⟩
  constructor
  · have hsum := Finset.sum_le_sum (s := B) (f := fun _ => lo) (fun u hu =>
        (degrees u hu).1.trans (exclusive_bound bd H f (Finset.mem_erase.mp hu).2 codeg))
    rw [Finset.sum_add_distrib, ← Finset.card_biUnion pairwise] at hsum
    simp only [Finset.sum_const, nsmul_eq_mul, hB] at hsum
    exact hsum.trans (Nat.add_le_add_right (Finset.card_le_card hprivate) _)
  · have hcover : killers bd H v f ⊆ B.biUnion (through bd H) := by
      intro t ht
      obtain ⟨htH, hvt, hnd⟩ := Finset.mem_filter.mp ht
      obtain ⟨u, huf, hut⟩ := Finset.not_disjoint_iff.mp hnd
      exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_erase.mpr ⟨fun h => hvt (h ▸ hut), huf⟩,
        Finset.mem_filter.mpr ⟨htH, hut⟩⟩
    have hb := Finset.card_biUnion_le_card_mul B (through bd H) hi (fun u hu => (degrees u hu).2)
    rw [hB] at hb
    exact (Finset.card_le_card hcover).trans hb

/-- After choosing t, keep the available edges disjoint from it. -/
def afterPick (H : Finset E) (t : E) := H.filter (fun f => Disjoint (bd f) (bd t))

omit [DecidableEq E] in
theorem loss_add_surviving {H : Finset E} {v : V} {t : E} (hv : v ∉ bd t) :
    loss bd H v t + (through bd (afterPick bd H t) v).card = (through bd H v).card := by
  classical
  have hs : through bd (afterPick bd H t) v =
      (through bd H v).filter (fun f => Disjoint (bd f) (bd t)) := by
    ext f
    simp [afterPick, through, and_assoc, and_comm]
  rw [loss, hs]
  simp only [hv, not_false_eq_true, true_and]
  rw [Nat.add_comm, Finset.card_filter_add_card_filter_not]

omit [DecidableEq E] in
private theorem sum_loss (H : Finset E) (v : V) :
    ∑ t ∈ H, loss bd H v t = ∑ f ∈ through bd H v, (killers bd H v f).card := by
  classical
  simp only [loss, killers, Finset.card_filter]
  rw [Finset.sum_comm]

/-- Conditional drift with the denominator |H| cleared. No division is needed
when the greedy process has no next choice. -/
theorem drift_bounds {H : Finset E} {d c lo hi : ℕ} (v : V)
    (uniform : ∀ t ∈ H, (bd t).card = d)
    (codeg : ∀ x y, x ≠ y → (through bd H x ∩ through bd H y).card ≤ c)
    (degrees : ∀ f ∈ H, ∀ u ∈ bd f, lo ≤ (through bd H u).card ∧ (through bd H u).card ≤ hi) :
    let m := (through bd H v).card
    let k := d-1
    m*(k*lo) ≤ (∑ t ∈ H, loss bd H v t) + m*(k*(k*c)) ∧
      (∑ t ∈ H, loss bd H v t) ≤ m*(k*hi) := by
  have hb (f) (hf : f ∈ through bd H v) := killers_bounds bd (Finset.mem_filter.mp hf).2 codeg
    (fun u hu => degrees f (Finset.mem_filter.mp hf).1 u (Finset.mem_erase.mp hu).2)
  simp only [sum_loss]
  have loSum := Finset.sum_le_sum (s := through bd H v) (f := fun _ => (d-1)*lo)
    (fun f hf => by simpa only [uniform f (Finset.mem_filter.mp hf).1] using (hb f hf).1)
  have hiSum := Finset.sum_le_sum (s := through bd H v) (g := fun _ => (d-1)*hi)
    (fun f hf => by simpa only [uniform f (Finset.mem_filter.mp hf).1] using (hb f hf).2)
  simpa only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Nat.cast_id] using And.intro loSum hiSum

theorem loss_le {H : Finset E} {v : V} {t : E} {c : ℕ}
    (codeg : ∀ x y, x ≠ y → (through bd H x ∩ through bd H y).card ≤ c) :
    loss bd H v t ≤ (bd t).card*c := by
  classical
  by_cases hv : v ∈ bd t
  · simp [loss, hv]
  · let X := (bd t).biUnion (fun u => through bd H v ∩ through bd H u)
    have hs : ((through bd H v).filter (fun f => v ∉ bd t ∧ ¬ Disjoint (bd f) (bd t))) ⊆ X := by
      intro f hf
      obtain ⟨hf, _, hdis⟩ := Finset.mem_filter.mp hf
      obtain ⟨u, huf, hut⟩ := Finset.not_disjoint_iff.mp hdis
      exact Finset.mem_biUnion.mpr ⟨u, hut, Finset.mem_inter.mpr ⟨hf,
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1, huf⟩⟩⟩
    exact (Finset.card_le_card hs).trans (Finset.card_biUnion_le_card_mul _ _ _
      (fun u hu => codeg v u (fun h => hv (h ▸ hu))))

/-- The conditional second moment is at most dc times the conditional mean. -/
theorem second_moment {H : Finset E} {d c : ℕ} (v : V) (uniform : ∀ t ∈ H, (bd t).card = d)
    (codeg : ∀ x y, x ≠ y → (through bd H x ∩ through bd H y).card ≤ c) :
    (∑ t ∈ H, (loss bd H v t)^2) ≤ (d*c) * ∑ t ∈ H, loss bd H v t := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht => ?_
  rw [sq]
  exact Nat.mul_le_mul_right _ ((loss_le bd codeg).trans_eq (congrArg (· * c) (uniform t ht)))

omit [DecidableEq E] in
/-- Count the available choices by their unique live slot. -/
theorem card_eq_slot_sum (H : Finset E) (slots : Finset V)
    (oneSlot : ∀ t ∈ H, (slots.filter (· ∈ bd t)).card = 1) :
    H.card = ∑ v ∈ slots, (through bd H v).card := by
  classical
  have h : ∑ t ∈ H, (slots.filter (· ∈ bd t)).card = H.card := by
    simpa using Finset.sum_const_nat oneSlot
  rw [← h]
  simp only [through, Finset.card_filter]
  rw [Finset.sum_comm]

end DesignThresholds.Shared.Greedy
