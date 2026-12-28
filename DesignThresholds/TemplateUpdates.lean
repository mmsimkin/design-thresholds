module

public import DesignThresholds.Cascade
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

/-! Incidence and dependency charges for the dynamic template in §4.
Occurrence identifiers distinguish equal blocks issued at different times. -/
namespace DesignThresholds.Template
variable {V I O : Type*} [Fintype V] [DecidableEq V] [DecidableEq O]

/-- A bound at rank j on labelled occurrences bounds all smaller degrees. -/
theorem occurrences_through (A : Finset O) (block : O → Finset V) (S : Finset V) {j : ℕ}
    (hj : S.card ≤ j) (large : ∀ t ∈ A, j ≤ (block t).card) {b : ℝ}
    (ridge : ∀ R : Finset V, R.card = j → S ⊆ R → ((A.filter (R ⊆ block ·)).card:ℝ) ≤ b) :
    ((A.filter (S ⊆ block ·)).card:ℝ) ≤ ((Fintype.card V - S.card).choose (j-S.card):ℝ)*b := by
  classical
  let U := (Finset.univ \ S).powersetCard (j-S.card)
  let containing (D : Finset V) := A.filter (S ∪ D ⊆ block ·)
  have cover : A.filter (S ⊆ block ·) ⊆ U.biUnion containing := by
    intro t ht
    obtain ⟨ht,hs⟩ := Finset.mem_filter.mp ht
    obtain ⟨R,sR,Rt,size⟩ := Finset.exists_subsuperset_card_eq hs hj (large t ht)
    have mem : R \ S ∈ U := Finset.mem_powersetCard.mpr ⟨
      fun _ h => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp h).2⟩,by rw [Finset.card_sdiff_of_subset sR,size]⟩
    exact Finset.mem_biUnion.mpr ⟨R \ S,mem,Finset.mem_filter.mpr ⟨ht,by rwa [Finset.union_sdiff_of_subset sR]⟩⟩
  have bounds (D : Finset V) (hD : D ∈ U) : ((containing D).card:ℝ) ≤ b := by
    obtain ⟨ss,size⟩ := Finset.mem_powersetCard.mp hD
    have hd : Disjoint S D := Finset.disjoint_left.mpr (fun _ hs h => (Finset.mem_sdiff.mp (ss h)).2 hs)
    apply ridge _ _ Finset.subset_union_left
    rw [Finset.card_union_of_disjoint hd,size]
    omega
  calc
    _ ≤ ((∑ D ∈ U, (containing D).card:ℕ):ℝ) := Nat.cast_le.mpr ((Finset.card_le_card cover).trans (Finset.card_biUnion_le ..))
    _ ≤ ∑ _D ∈ U, b := by rw [Nat.cast_sum]; exact Finset.sum_le_sum bounds
    _ = _ := by simp [U,Finset.card_sdiff_of_subset (Finset.subset_univ S),nsmul_eq_mul]

omit [Fintype V] [DecidableEq V] in
/-- The inclusion of abstract indices propagates through recursive discards. -/
theorem dependency_subset (index : I → Finset V) (depends : I → I → Prop)
    (edge : ∀ i j, depends i j → index i ⊆ index j) {i j : I}
    (chain : Relation.ReflTransGen depends i j) : index i ⊆ index j := by
  induction chain with
  | refl => rfl
  | tail _ step ih => exact ih.trans (edge _ _ step)

omit [Fintype V] in
/-- Charge all recursive removals to the abstract occurrence degrees of directly hit records. -/
theorem discarded_by_records (hit : Finset I) (occ : Finset O) (block : O → Finset V)
    (index : I → Finset V) (depends : I → I → Prop) (edge : ∀ i j, depends i j → index i ⊆ index j)
    (removed : Finset O)
    (reason : ∀ t ∈ removed, t ∈ occ ∧ ∃ i ∈ hit, ∃ j, Relation.ReflTransGen depends i j ∧ index j ⊆ block t) :
    removed.card ≤ ∑ i ∈ hit, (occ.filter (index i ⊆ block ·)).card := by
  classical
  apply le_trans (Finset.card_le_card (t := hit.biUnion fun i => occ.filter (index i ⊆ block ·)) _) (Finset.card_biUnion_le ..)
  intro t ht
  obtain ⟨mem,i,hi,j,chain,inside⟩ := reason t ht
  exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨mem,(dependency_subset index depends edge chain).trans inside⟩⟩

/-- Directly hit level-k records cause at most M B a^(j-k) n^(j+1-c) removals
when the abstract ridge degree at j=r−1 is at most B n. -/
theorem lower_record_cost (hit : Finset I) (occ : Finset O) (block : O → Finset V)
    (index : I → Finset V) (depends : I → I → Prop)
    (edge : ∀ i j, depends i j → index i ⊆ index j) (removed : Finset O)
    (reason : ∀ t ∈ removed, t ∈ occ ∧ ∃ i ∈ hit, ∃ j, Relation.ReflTransGen depends i j ∧ index j ⊆ block t)
    {c k j : ℕ} {a n M B : ℝ} (ck : c ≤ k) (kj : k ≤ j) (hn : 0 ≤ n) (hB : 0 ≤ B)
    (ambient : (Fintype.card V : ℝ) ≤ a*n) (size : ∀ i ∈ hit, (index i).card = k)
    (large : ∀ t ∈ occ, j ≤ (block t).card)
    (hitBound : (hit.card:ℝ) ≤ M*n^(k-c))
    (ridge : ∀ R : Finset V, R.card = j → ((occ.filter (R ⊆ block ·)).card:ℝ) ≤ B*n) :
    (removed.card:ℝ) ≤ M*B*a^(j-k)*n^(j+1-c) := by
  have bound (i : I) (hi : i ∈ hit) :
      ((occ.filter (index i ⊆ block ·)).card:ℝ) ≤ (a*n)^(j-k)*(B*n) := by
    have H := occurrences_through occ block (index i) (by rw [size i hi]; exact kj) large (fun R hr _ => ridge R hr)
    rw [size i hi] at H
    apply H.trans (mul_le_mul_of_nonneg_right _ (mul_nonneg hB hn))
    have comb := (Nat.choose_le_pow (Fintype.card V-k) (j-k)).trans
      (Nat.pow_le_pow_left (Nat.sub_le _ _) (j-k))
    exact (show (((Fintype.card V-k).choose (j-k):ℕ):ℝ) ≤ (Fintype.card V:ℝ)^(j-k) by exact_mod_cast comb).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) ambient _)
  have rem := (Nat.cast_le (α := ℝ)).mpr (discarded_by_records hit occ block index depends edge removed reason)
  rw [Nat.cast_sum] at rem
  have pos : 0 ≤ (a*n)^(j-k)*(B*n) :=
    mul_nonneg (pow_nonneg ((Nat.cast_nonneg _).trans ambient) _) (mul_nonneg hB hn)
  calc
    _ ≤ ∑ _i ∈ hit, (a*n)^(j-k)*(B*n) := rem.trans (Finset.sum_le_sum bound)
    _ ≤ (M*n^(k-c))*((a*n)^(j-k)*(B*n)) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hitBound pos
    _ = _ := by
      rw [mul_pow, show j+1-c = (k-c)+(j-k)+1 by omega, pow_succ,pow_add]
      ring

/-- Each occurrence charged to a retired physical face comes from one of its
current records. Bounded physical multiplicity and bounded sharing give constant cost. -/
theorem retirement_cost {F : Type*} [DecidableEq F] [DecidableEq I]
    (records : Finset I) (uses : I → Finset F) (f : F) (users : I → Finset O)
    (removed : Finset O) {B D : ℕ} (physical : (records.filter (f ∈ uses ·)).card ≤ B)
    (sharing : ∀ i ∈ records, (users i).card ≤ D)
    (reason : ∀ t ∈ removed, ∃ i ∈ records, f ∈ uses i ∧ t ∈ users i) :
    removed.card ≤ B*D := by
  classical
  let hit := records.filter (f ∈ uses ·)
  have inc : removed ⊆ hit.biUnion users := by
    intro t ht
    obtain ⟨i,hi,hf,mem⟩ := reason t ht
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hf⟩,mem⟩
  calc
    removed.card ≤ ∑ i ∈ hit, (users i).card := (Finset.card_le_card inc).trans (Finset.card_biUnion_le ..)
    _ ≤ ∑ _i ∈ hit, D := Finset.sum_le_sum (fun i hi => sharing i (Finset.mem_filter.mp hi).1)
    _ ≤ B*D := by simp only [Finset.sum_const,nsmul_eq_mul]; exact Nat.mul_le_mul_right D physical

/-- Sum charges over a prefix, counting reissues under separate occurrence identifiers. -/
theorem prefix_issuance {T : Type*} (edits : Finset T) (kind : T → ℕ) (r : ℕ)
    (initial : Finset O) (issued : T → Finset O) (allIssued : Finset O)
    (cover : allIssued ⊆ initial ∪ edits.biUnion issued)
    (levels : ∀ t ∈ edits, kind t ≤ r)
    {n ε C D : ℝ} (start : (initial.card:ℝ) ≤ C*ε*n^r)
    (repair : ∀ t ∈ edits, (issued t).card ≤
      (if kind t = r then D else C*ε*n^(r-kind t) : ℝ)) :
    (allIssued.card:ℝ) ≤ C*ε*n^r +
      (∑ c ∈ Finset.range r, ((edits.filter (kind · = c)).card:ℝ)*(C*ε*n^(r-c))) +
      ((edits.filter (kind · = r)).card:ℝ)*D := by
  classical
  let price (c : ℕ) := if c = r then D else C*ε*n^(r-c)
  have eq : ∑ t ∈ edits, price (kind t) =
      ∑ c ∈ Finset.range (r+1), ((edits.filter (kind · = c)).card:ℝ)*price c := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (r+1)) (g := kind)
      (fun t ht => Finset.mem_range.mpr (Nat.lt_succ_of_le (levels t ht))) (fun t => price (kind t))]
    apply Finset.sum_congr rfl
    intro c hc
    calc
      _ = ∑ _t ∈ edits.filter (kind · = c), price c :=
        Finset.sum_congr rfl (fun t ht => congrArg price (Finset.mem_filter.mp ht).2)
      _ = _ := by simp [nsmul_eq_mul]
  have bound := (Finset.card_le_card cover).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add_left (Finset.card_biUnion_le ..) initial.card))
  have h : (allIssued.card:ℝ) ≤ initial.card+∑ t ∈ edits, ((issued t).card:ℝ) := by exact_mod_cast bound
  apply h.trans
  calc
    _ ≤ C*ε*n^r+∑ t ∈ edits, price (kind t) := add_le_add start (Finset.sum_le_sum repair)
    _ = _ := by
      rw [eq,Finset.sum_range_succ,← add_assoc]
      simp only [price,if_true]
      congr 2
      apply Finset.sum_congr rfl
      intro c hc
      rw [ite_eq_right (Nat.ne_of_lt (Finset.mem_range.mp hc))]

end DesignThresholds.Template
