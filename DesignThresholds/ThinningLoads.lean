module

public import DesignThresholds.ReserveThinning
public import DesignThresholds.PatternConcentration
public import DesignThresholds.LowerTail

@[expose] public section

/-! Physical coordinate loads for the central extension count under the final
independent thinning in §7. -/
noncomputable section
namespace DesignThresholds.ReserveThinning
variable {V : Type*} [DecidableEq V]

/-- Number of eligible central blocks at e which require the sampling bit at f. -/
def load (H X : Finset (Finset V)) (r : ℕ) (e f : Finset V) : ℕ :=
  ((central H X r e).filter fun t => f ∈ others r e t).card

/-- A change at f affects only central candidates counted by its load. -/
theorem central_oscillation (H X : Finset (Finset V)) (r : ℕ) (e : Finset V)
    {f : Finset V} (hf : f ∈ X) {Y : Finset (Finset V)} (sub : Y ⊆ X) :
    |((central H (insert f Y) r e).card:ℝ) - (central H Y r e).card| ≤ load H X r e f := by
  have h := Pattern.count_difference (central H X r e) (others r e) Y f
  unfold Pattern.count at h
  rw [central_filter (Finset.insert_subset hf sub),central_filter sub] at h
  exact h

/-- Each eligible block contributes once at each of its nonroot faces. -/
theorem total_load {H X : Finset (Finset V)} {q : ℕ} (r : ℕ) (e : Finset V)
    (size : ∀ t ∈ H, t.card = q) :
    ∑ f ∈ X, load H X r e f = (central H X r e).card*(q.choose r-1) := by
  classical
  simp only [load,Finset.card_filter]
  rw [Finset.sum_comm]
  have tally (t) (ht : t ∈ central H X r e) :
      (X.filter (fun f => f ∈ others r e t)).card = q.choose r-1 := by
    obtain ⟨ht,he,sub⟩ := Finset.mem_filter.mp ht
    rw [Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr sub]
    simp only [others,Finset.card_erase_of_mem he,Finset.card_powersetCard,size t ht]
  calc
    _ = ∑ _t ∈ central H X r e, (q.choose r-1) := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [← Finset.card_filter,tally t ht]
    _ = _ := by simp

private theorem central_sub_star {H U : Finset (Finset V)} (sub : H ⊆ U)
    (X : Finset (Finset V)) (r : ℕ) (e : Finset V) : central H X r e ⊆ star U e := by
  intro t ht
  obtain ⟨ht,he,_⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨sub ht,(Finset.mem_powersetCard.mp he).1⟩

private theorem load_le_union_star {H U : Finset (Finset V)} (sub : H ⊆ U)
    (X : Finset (Finset V)) (r : ℕ) (e f : Finset V) :
    load H X r e f ≤ (star U (e ∪ f)).card := by
  apply Finset.card_le_card
  intro t ht
  obtain ⟨hc,hf⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht,he⟩ := Finset.mem_filter.mp (central_sub_star sub X r e hc)
  exact Finset.mem_filter.mpr ⟨ht,Finset.union_subset he
    (Finset.mem_powersetCard.mp (Finset.mem_erase.mp hf).2).1⟩

@[simp] theorem load_self (H X : Finset (Finset V)) (r : ℕ) (e : Finset V) :
    load H X r e e = 0 := by simp [load,others]

/-- The two deterministic inputs to concentration in an ordinary host. -/
theorem ordinary_load_bounds {n q r : ℕ} (hrq : r < q) {H X : Finset (Finset (Fin n))}
    (host : H ⊆ ordinary n q) (faces : X ⊆ ordinary n r) {e : Finset (Fin n)}
    (root : e ∈ ordinary n r) :
    (∀ f ∈ X, load H X r e f ≤ n^(q-r-1)) ∧
      ∑ f ∈ X, load H X r e f ≤ (q.choose r-1)*n^(q-r) := by
  constructor
  · intro f hf
    by_cases eq : e = f
    · simp [eq]
    · exact (load_le_union_star host X r e f).trans (ordinary_codegree_le root (faces hf) eq hrq)
  · rw [total_load r e (fun t ht => mem_ordinary.mp (host ht)),mul_comm]
    apply Nat.mul_le_mul_left
    apply (Finset.card_le_card (central_sub_star host X r e)).trans
    rw [card_ordinary_star _ ((mem_ordinary.mp root).le.trans hrq.le),mem_ordinary.mp root]
    exact (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left (Nat.sub_le ..) _)

/-- The same deterministic inputs when each of the q parts has n vertices. -/
theorem partite_load_bounds {n q r : ℕ} {H X : Finset (Finset (Fin q × Fin n))}
    (host : H ⊆ partite q n q) (faces : X ⊆ partite q n r) {e : Finset (Fin q × Fin n)}
    (root : e ∈ partite q n r) :
    (∀ f ∈ X, load H X r e f ≤ n^(q-r-1)) ∧
      ∑ f ∈ X, load H X r e f ≤ (q.choose r-1)*n^(q-r) := by
  constructor
  · intro f hf
    by_cases eq : e = f
    · simp [eq]
    · apply (load_le_union_star host X r e f).trans
      simpa only [star_inter] using card_partite_codegree_le root (faces hf) eq
  · rw [total_load r e (fun t ht => (mem_partite.mp (host ht)).1),mul_comm]
    apply Nat.mul_le_mul_left
    exact (Finset.card_le_card (central_sub_star host X r e)).trans_eq (card_partite_face_star root)

/-- Number of sampled coordinates on a fixed set of faces, as used to
measure a projection at a given partial assignment. -/
def intersectionCount {E : Type*} [DecidableEq E] (slice Y : Finset E) : ℝ :=
  (slice ∩ Y).card

theorem intersection_oscillation {E : Type*} [DecidableEq E] (slice Y : Finset E) (f : E) :
    |intersectionCount slice (insert f Y) - intersectionCount slice Y| ≤
      if f ∈ slice then (1:ℝ) else 0 := by
  classical
  by_cases hf : f ∈ slice
  · by_cases old : f ∈ Y
    · simp [old,hf]
    · have eq : slice ∩ insert f Y = insert f (slice ∩ Y) := by ext x; by_cases h : x=f <;> simp [h,hf]
      have hn : f ∉ slice ∩ Y := fun h => old (Finset.mem_inter.mp h).2
      simp [intersectionCount,eq,Finset.card_insert_of_notMem hn,hf]
  · have eq : slice ∩ insert f Y = slice ∩ Y := by ext x; by_cases h : x=f <;> simp [h,hf]
    simp [intersectionCount,eq,hf]

/-- Exact mean of the sampled intersection for any weights supported on X. -/
theorem expected_intersection {E : Type*} [DecidableEq E] (X slice : Finset E)
    (w : E → ℝ) (support : ∀ e ∉ X, w e = 0) :
    VariableBernoulli.expect X w (intersectionCount slice) = ∑ f ∈ slice, w f := by
  classical
  have h := VariableBernoulli.expected_count X w (slice ∩ X) (fun e => {e})
    (fun _ he => Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp he).2)
  simp only [Finset.prod_singleton] at h
  rw [← Finset.sum_subset (s₁ := slice ∩ X) (s₂ := slice) Finset.inter_subset_left (by
    intro e he h
    exact support e (fun hX => h (Finset.mem_inter.mpr ⟨he,hX⟩))),← h]
  unfold VariableBernoulli.expect
  apply Finset.sum_congr rfl
  intro Y hY
  have eq : (slice ∩ X).filter (fun f => ({f}:Finset E) ⊆ Y) = slice ∩ Y := by
    ext e
    simp only [Finset.mem_inter,Finset.mem_filter,Finset.singleton_subset_iff]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,Finset.mem_powerset.mp hY h.2⟩,h.2⟩⟩
  simp only [eq,intersectionCount]

/-- A projection slice on one more part has at most n coordinates of
nonzero oscillation, even before restricting to the reserve X. -/
theorem projection_load_bound {q n : ℕ} (X : Finset (Finset (Fin q × Fin n)))
    (S : Finset (Fin q)) (I : Finset (Fin q × Fin n)) (incident : I.image Prod.fst ⊆ S)
    (inj : Set.InjOn Prod.fst (I : Set (Fin q × Fin n))) (ridge : S.card = I.card + 1) :
    let slice := star ((partite q n S.card).filter (fun t => t.image Prod.fst = S)) I
    (∑ f ∈ X, if f ∈ slice then 1 else 0) ≤ n := by
  dsimp only
  rw [← Finset.card_filter]
  have sub : X.filter (fun f => f ∈ star ((partite q n S.card).filter (fun t => t.image Prod.fst = S)) I) ⊆
      star ((partite q n S.card).filter (fun t => t.image Prod.fst = S)) I :=
    fun _ hf => (Finset.mem_filter.mp hf).2
  apply (Finset.card_le_card sub).trans_eq
  rw [card_partite_star_fixed_parts S I incident inj]
  simp [ridge]

/-- The actual mean of each incident part-type projection after final thinning. -/
theorem expected_projection {q n r : ℕ} {H X : Finset (Finset (Fin q × Fin n))}
    (host : H ⊆ partite q n q) (I : Finset (Fin q × Fin n)) (S : Finset (Fin q))
    (size : S.card = r) (incident : I.image Prod.fst ⊆ S) :
    VariableBernoulli.expect X (inclusion H X r n (q-r))
      (intersectionCount (star ((partite q n S.card).filter (fun t => t.image Prod.fst = S)) I)) =
        (degree (H.filter (fun t => t.powersetCard r ⊆ X)) I : ℝ) / (n:ℝ)^(q-r) := by
  rw [expected_intersection X _ _ (fun _ hf => inclusion_eq_zero hf ..)]
  exact partite_projection host I S size incident

end DesignThresholds.ReserveThinning
