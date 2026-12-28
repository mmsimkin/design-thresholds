module

public import DesignThresholds.PatternLoads
public import DesignThresholds.Isolation
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Placement loss and overloaded lower sets for the availability test in §6. -/
noncomputable section
namespace DesignThresholds.Overload
variable {P V : Type*} [DecidableEq P] [DecidableEq V] [Fintype P] [Fintype V]

/-- A position realizes its prescribed old labels together with the image of
its variable slots under the same full assignment. -/
def lost (A : Finset (P → V)) (fixed : Finset V) (slots : Finset P)
    (forbid : Finset (Finset V)) : Finset (P → V) :=
  A.filter (fun f => fixed ∪ slots.image f ∈ forbid)

/-- Through the fixed labels there are deg(forbid,fixed) possible physical
sets. Fixing one restricts every tested slot to an alphabet of size k. -/
theorem position_bound (A : Finset (P → V)) (fixed : Finset V) (slots : Finset P)
    (forbid : Finset (Finset V)) {k : ℕ} (rank : ∀ F ∈ forbid, F.card = k) :
    (lost A fixed slots forbid).card ≤ degree forbid fixed *
      (k^slots.card*(Fintype.card V)^(Fintype.card P-slots.card)) := by
  classical
  let hit (F : Finset V) := A.filter (fun f => fixed ∪ slots.image f = F)
  have sub : lost A fixed slots forbid ⊆ (star forbid fixed).biUnion hit := by
    intro f hf
    obtain ⟨hf,mem⟩ := Finset.mem_filter.mp hf
    exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_filter.mpr ⟨mem,Finset.subset_union_left⟩,
      Finset.mem_filter.mpr ⟨hf,rfl⟩⟩
  apply (Finset.card_le_card sub).trans (Finset.card_biUnion_le_card_mul _ _ _ ?_)
  intro F hF
  have h := Pattern.assignments_bound (hit F) slots F (by
    intro f hf j hj
    rw [← (Finset.mem_filter.mp hf).2]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem f hj))
  rwa [rank F (Finset.mem_filter.mp hF).1] at h

/-- A union of all possible position losses in the same assignment pool.
The index can distinguish face tests from role tests, even when positions
have identical physical images. -/
def losses {I : Type*} (A : Finset (P → V)) (positions : Finset I)
    (fixed : I → Finset V) (slots : I → Finset P) (forbid : I → Finset (Finset V)) :=
  positions.biUnion (fun i => lost A (fixed i) (slots i) (forbid i))

omit [DecidableEq P] [Fintype V] in
theorem mem_losses {I : Type*} {A : Finset (P → V)} {positions : Finset I}
    {fixed : I → Finset V} {slots : I → Finset P} {forbid : I → Finset (Finset V)} {f : P → V} :
    f ∈ losses A positions fixed slots forbid ↔
      f ∈ A ∧ ∃ i ∈ positions, fixed i ∪ (slots i).image f ∈ forbid i := by
  simp [losses,lost]
  aesop

/-- Loss is at most σ n^v times the displayed constant. In a host with b
parts of size n, b^(v-j) accounts for the free alphabet after fixing j slots.
The hypotheses express the root passing the overload tests for these positions. -/
theorem loss_bound {I : Type*} (A : Finset (P → V)) (positions : Finset I)
    (fixed : I → Finset V) (slots : I → Finset P) (forbid : I → Finset (Finset V))
    (rank : I → ℕ) {n b : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) (ambient : Fintype.card V ≤ b*n)
    (uniform : ∀ i ∈ positions, ∀ F ∈ forbid i, F.card = rank i)
    (width : ∀ i ∈ positions, (slots i).card = rank i - (fixed i).card)
    (nonover : ∀ i ∈ positions, (degree (forbid i) (fixed i):ℝ) ≤ σ*(n:ℝ)^(rank i-(fixed i).card)) :
    ((losses A positions fixed slots forbid).card:ℝ) ≤
      (∑ i ∈ positions, ((rank i)^(slots i).card*b^(Fintype.card P-(slots i).card):ℕ)) *
        (σ*(n:ℝ)^(Fintype.card P)) := by
  classical
  have raw : ((losses A positions fixed slots forbid).card:ℝ) ≤
      ∑ i ∈ positions, ((lost A (fixed i) (slots i) (forbid i)).card:ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le (s := positions) (t := fun i => lost A (fixed i) (slots i) (forbid i)))
  apply raw.trans
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  let j := (slots i).card
  let v := Fintype.card P
  have jle : j ≤ v := Finset.card_le_univ _
  have h := position_bound A (fixed i) (slots i) (forbid i) (uniform i hi)
  have hdeg := nonover i hi
  rw [← width i hi] at hdeg
  have ncap : (Fintype.card V:ℝ)^(v-j) ≤ (b:ℝ)^(v-j)*(n:ℝ)^(v-j) := by
    rw [← mul_pow]
    exact_mod_cast Nat.pow_le_pow_left ambient (v-j)
  calc
    ((lost A (fixed i) (slots i) (forbid i)).card:ℝ) ≤
        (degree (forbid i) (fixed i):ℝ)*((rank i:ℝ)^j*(Fintype.card V:ℝ)^(v-j)) := by exact_mod_cast h
    _ ≤ σ*(n:ℝ)^j*((rank i:ℝ)^j*((b:ℝ)^(v-j)*(n:ℝ)^(v-j))) :=
      mul_le_mul hdeg (mul_le_mul_of_nonneg_left ncap (by positivity)) (by positivity) (by positivity)
    _ = _ := by
      change _ = (rank i:ℝ)^j*(b:ℝ)^(v-j)*(σ*(n:ℝ)^v)
      rw [show (n:ℝ)^v = (n:ℝ)^j*(n:ℝ)^(v-j) by rw [← pow_add,Nat.add_sub_of_le jle]]
      ring

/-- At most half the base placement supply is lost at this root when the
explicit sum of position constants fits the chosen overload tolerance. -/
theorem surviving_placements {I : Type*} (A : Finset (P → V)) (positions : Finset I)
    (fixed : I → Finset V) (slots : I → Finset P) (forbid : I → Finset (Finset V))
    (rank : I → ℕ) {n b : ℕ} {σ c : ℝ} (hσ : 0 ≤ σ) (ambient : Fintype.card V ≤ b*n)
    (uniform : ∀ i ∈ positions, ∀ F ∈ forbid i, F.card = rank i)
    (width : ∀ i ∈ positions, (slots i).card = rank i - (fixed i).card)
    (nonover : ∀ i ∈ positions, (degree (forbid i) (fixed i):ℝ) ≤ σ*(n:ℝ)^(rank i-(fixed i).card))
    (base : c*(n:ℝ)^(Fintype.card P) ≤ A.card)
    (small : (∑ i ∈ positions, ((rank i)^(slots i).card*b^(Fintype.card P-(slots i).card):ℕ):ℝ)*σ ≤ c/2) :
    c/2*(n:ℝ)^(Fintype.card P) ≤ ((A \ losses A positions fixed slots forbid).card:ℝ) := by
  have loss := loss_bound A positions fixed slots forbid rank hσ ambient uniform width nonover
  have sub : losses A positions fixed slots forbid ⊆ A := fun _ h => (mem_losses.mp h).1
  have partition := Finset.card_sdiff_add_card_eq_card sub
  have eq := congrArg (fun t : ℕ => (t:ℝ)) partition
  push_cast at eq
  have budget := mul_le_mul_of_nonneg_right small (pow_nonneg (Nat.cast_nonneg n) (Fintype.card P))
  rw [Nat.cast_sum] at loss
  linarith only [eq,base,loss,budget]

/-- Filter candidates by a strict positive degree threshold, including the
candidate ∅ when considering size zero. -/
def heavy (candidates H : Finset (Finset V)) (threshold : ℝ) :=
  candidates.filter (fun I => threshold < (degree H I:ℝ))

omit [Fintype V] in
theorem heavy_incidence (candidates H : Finset (Finset V)) (h k : ℕ) (threshold : ℝ)
    (size : ∀ I ∈ candidates, I.card = h) (rank : ∀ F ∈ H, F.card = k) :
    ((heavy candidates H threshold).card:ℝ)*threshold ≤ (H.card:ℝ)*(k.choose h) := by
  classical
  let bad := heavy candidates H threshold
  have bound := Finset.card_nsmul_le_card_nsmul (s := bad) (t := H)
    (m := threshold) (n := (k.choose h:ℝ)) (fun I F => I ⊆ F)
    (fun I hI => by
      change threshold ≤ (degree H I : ℝ)
      have hh : threshold < (degree H I : ℝ) := (Finset.mem_filter.mp hI).2
      exact hh.le) (fun F hF => by
      apply Nat.cast_le.mpr
      have sub : bad.bipartiteBelow (fun I F => I ⊆ F) F ⊆ F.powersetCard h := by
        intro I hI
        obtain ⟨hb,hsub⟩ := Finset.mem_filter.mp hI
        exact Finset.mem_powersetCard.mpr ⟨hsub,size I (Finset.mem_filter.mp hb).1⟩
      simpa only [Finset.card_powersetCard,rank F hF] using Finset.card_le_card sub)
  simpa only [nsmul_eq_mul] using bound

omit [Fintype V] in
private theorem scaled_heavy (candidates H : Finset (Finset V)) {h k n : ℕ} {σ D : ℝ}
    (hσ : 0 < σ) (hn : 0 < n) (level : h ≤ k) (size : ∀ I ∈ candidates, I.card = h)
    (rank : ∀ F ∈ H, F.card = k) (supply : (H.card:ℝ) ≤ D*(n:ℝ)^k) :
    ((heavy candidates H (σ*(n:ℝ)^(k-h))).card:ℝ) ≤ (D*(k.choose h)/σ)*(n:ℝ)^h := by
  have bound := heavy_incidence candidates H h k (σ*(n:ℝ)^(k-h)) size rank
  have cost := bound.trans (mul_le_mul_of_nonneg_right supply (Nat.cast_nonneg _))
  rw [show (n:ℝ)^k = (n:ℝ)^(k-h)*(n:ℝ)^h by rw [← pow_add,Nat.sub_add_cancel level]] at cost
  apply le_of_mul_le_mul_right (a := σ*(n:ℝ)^(k-h)) _ (by positivity)
  apply cost.trans_eq
  field_simp

omit [Fintype V] in
/-- Paper's (over) for face and role forbiddances together. The constants CU
and CV are those in the two global cardinality estimates; h=0 is included. -/
theorem overloaded_sets (candidates U B : Finset (Finset V)) {h r q n k : ℕ} {σ ν CU CV : ℝ}
    (hσ : 0 < σ) (hn : 0 < n) (level : h ≤ r) (hrq : r ≤ q)
    (size : ∀ I ∈ candidates, I.card = h) (faces : ∀ F ∈ U, F.card = r)
    (blocks : ∀ F ∈ B, F.card = q)
    (globalU : (U.card:ℝ) ≤ CU*(ν*(n:ℝ)^r+k))
    (globalB : (B.card:ℝ) ≤ CV*(ν*(n:ℝ)^r+k)*(n:ℝ)^(q-r)) :
    (((heavy candidates U (σ*(n:ℝ)^(r-h))) ∪ heavy candidates B (σ*(n:ℝ)^(q-h))).card:ℝ) ≤
      ((CU*(r.choose h)+CV*(q.choose h))/σ)*(ν+k/(n:ℝ)^r)*(n:ℝ)^h := by
  have scale : (ν+k/(n:ℝ)^r)*(n:ℝ)^r = ν*(n:ℝ)^r+k := by
    field_simp
  have pu := scaled_heavy candidates U hσ hn level size faces (D := CU*(ν+k/(n:ℝ)^r)) (by
    rw [mul_assoc,scale]; exact globalU)
  have pb := scaled_heavy candidates B hσ hn (level.trans hrq) size blocks (D := CV*(ν+k/(n:ℝ)^r)) (by
    rw [show (n:ℝ)^q = (n:ℝ)^r*(n:ℝ)^(q-r) by rw [← pow_add,Nat.add_sub_of_le hrq],← mul_assoc,
      mul_assoc CV,scale]; exact globalB)
  have union := (Nat.cast_le (α := ℝ)).mpr (Finset.card_union_le (heavy candidates U (σ*(n:ℝ)^(r-h)))
    (heavy candidates B (σ*(n:ℝ)^(q-h))))
  push_cast at union
  apply (union.trans (add_le_add pu pb)).trans_eq
  ring

end DesignThresholds.Overload
