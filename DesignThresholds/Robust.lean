module

public import DesignThresholds.Targets
public import DesignThresholds.PartiteStars

@[expose] public section

/-! The robust decomposition input (Theorem 2, §1) and its complete-host specialization. -/
noncomputable section
namespace DesignThresholds.Robust

variable {V : Type*} [DecidableEq V]

/-- All proper subfaces must be good, including the empty subface in positive rank. -/
def GoodFace (O : Set (Finset V)) (e : Finset V) : Prop := ∀ t ⊂ e, t ∈ O

def missing (O : Set (Finset V)) (ambient : ℕ → Finset (Finset V)) (I L : Finset V) :
    Finset V := by
  classical
  exact L.filter fun v => v ∉ I ∧ insert v I ∈ ambient (I.card+1) ∧ insert v I ∉ O

def defects (O : Set (Finset V)) (faces : Finset (Finset V)) (m : Finset V → ℕ) (lam : ℕ) :
    Finset (Finset V) := by
  classical
  exact faces.filter fun e => GoodFace O e ∧ m e ≠ lam

/-- The local hypotheses on the complex, demand and forbidden physical blocks.
In the ordinary setting the sole extension class is the entire vertex set. -/
structure Instance (ambient : ℕ → Finset (Finset V)) (classes : Finset (Finset V))
    (q r lam n : ℕ) (ζ : ℝ) (O : Set (Finset V)) (m : Finset V → ℕ)
    (Z : Finset (Finset V)) : Prop where
  empty_good : ∅ ∈ O
  legal : ∀ I ∈ O, I.card < r ∧ I ∈ ambient I.card
  downward : ∀ I ∈ O, ∀ S ⊆ I, S ∈ O
  extensions : ∀ I ∈ O, I.card + 1 < r → ∀ L ∈ classes,
    ((missing O ambient I L).card : ℝ) ≤ ζ*n
  bounded : ∀ e, m e ≤ lam
  supported : ∀ e, m e ≠ 0 → e ∈ ambient r ∧ GoodFace O e
  sparse : ∀ I ∈ ambient (r-1), (degree (defects O (ambient r) m lam) I : ℝ) ≤ ζ*n
  forbidden : Z ⊆ ambient q
  forbidden_degree : ∀ e ∈ ambient r, (degree Z e : ℝ) ≤ ζ*(n:ℝ)^(q-r)

/-- Incidence counts at every level below r, applied to the integer demand. -/
def OrdinaryDivisible (q r n : ℕ) (m : Finset (Fin n) → ℕ) : Prop :=
  ∀ i < r, ∀ I ∈ ordinary n i, (q-i).choose (r-i) ∣ ∑ e ∈ star (ordinary n r) I, m e

def projection {q n : ℕ} (m : Finset (Fin q × Fin n) → ℕ)
    (S : Finset (Fin q)) (I : Finset (Fin q × Fin n)) : ℕ :=
  ∑ e ∈ star ((partite q n S.card).filter (fun t => t.image Prod.fst = S)) I, m e

/-- Compare each smaller partial assignment across all incident r-types. -/
def Balanced (q r n : ℕ) (m : Finset (Fin q × Fin n) → ℕ) : Prop :=
  ∀ i < r, ∀ I ∈ partite q n i, ∀ S ∈ ordinary q r, ∀ T ∈ ordinary q r,
    I.image Prod.fst ⊆ S → I.image Prod.fst ⊆ T → projection m S I = projection m T I

def Decomposes (faces Z : Finset (Finset V)) (m : Finset V → ℕ) (H : Finset (Finset V)) : Prop :=
  ∃ Y ⊆ H \ Z, ∀ e ∈ faces, degree Y e = m e

def partClasses (q n : ℕ) : Finset (Finset (Fin q × Fin n)) :=
  Finset.univ.image fun i => Finset.univ.filter (fun x => x.1 = i)

/-- Theorem 2 in one setting. The tolerance and minimum order precede every choice
of complex, demands and prohibitions. The failure bound at positive n is n^(-a). -/
def Input (vertex : ℕ → Type*) [∀ n, DecidableEq (vertex n)]
    (ambient : ∀ n, ℕ → Finset (Finset (vertex n)))
    (classes : ∀ n, Finset (Finset (vertex n)))
    (congruent : ∀ n, (Finset (vertex n) → ℕ) → Prop) (q r lam : ℕ) (c : ℝ) : Prop :=
  ∀ a slack : ℝ, 0 < a → 0 < slack → ∃ ζ : ℝ, 0 < ζ ∧ ∃ N : ℕ, ∀ n ≥ N,
    ∀ (O : Set (Finset (vertex n))) (m : Finset (vertex n) → ℕ) (Z : Finset (Finset (vertex n))),
    Instance (ambient n) (classes n) q r lam n ζ O m Z → congruent n m →
      1 - Real.exp (-a * Real.log n) ≤ Bernoulli.prob (ambient n q)
        (rate (q-r) n c (r+a+slack)) (Decomposes (ambient n r) Z m)

def OrdinaryInput (q r lam : ℕ) : Prop :=
  Input Fin ordinary (fun _ => {Finset.univ}) (OrdinaryDivisible q r) q r lam (q-r).factorial

def PartiteInput (q r lam : ℕ) : Prop :=
  Input (fun n => Fin q × Fin n) (partite q) (partClasses q) (Balanced q r) q r lam 1

def complete (ambient : ℕ → Finset (Finset V)) (r : ℕ) : Set (Finset V) :=
  {I | I.card < r ∧ I ∈ ambient I.card}

def fullDemand (F : Finset (Finset V)) (lam : ℕ) (e : Finset V) :=
  if e ∈ F then lam else 0

theorem complete_instance (ambient : ℕ → Finset (Finset V)) (classes : Finset (Finset V))
    {n q r lam : ℕ} {ζ : ℝ} (hζ : 0 ≤ ζ) (hr : 1 ≤ r)
    (h0 : ∅ ∈ ambient 0) (hcard : ∀ k, ∀ e ∈ ambient k, e.card = k)
    (hdown : ∀ e, e ∈ ambient e.card → ∀ t ⊆ e, t ∈ ambient t.card) :
    Instance ambient classes q r lam n ζ (complete ambient r) (fullDemand (ambient r) lam) ∅ := by
  classical
  have hgood (e) (he : e ∈ ambient r) : GoodFace (complete ambient r) e := by
    intro t ht
    have h := hcard r e he
    exact ⟨(Finset.card_lt_card ht).trans_eq h, hdown e (by rwa [h]) t ht.1⟩
  refine ⟨⟨by simpa using (show 0 < r from hr), by simpa using h0⟩, fun _ h => h, ?_, ?_, ?_, ?_, ?_,
    Finset.empty_subset _, ?_⟩
  · intro I hI S hs
    exact ⟨(Finset.card_le_card hs).trans_lt hI.1, hdown I hI.2 S hs⟩
  · intro I _ hi L _
    have he : missing (complete ambient r) ambient I L = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨_, hv, hvalid, hbad⟩ := Finset.mem_filter.mp hv
      have hvc := Finset.card_insert_of_notMem hv
      exact hbad ⟨hvc.trans_lt hi, by rwa [hvc]⟩
    rw [he]; simp; positivity
  · intro e; simp only [fullDemand]; split <;> omega
  · intro e he
    by_cases hm : e ∈ ambient r
    · exact ⟨hm, hgood e hm⟩
    · simp [fullDemand, hm] at he
  · intro I _
    have he : defects (complete ambient r) (ambient r) (fullDemand (ambient r) lam) lam = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨hm, _, hn⟩ := Finset.mem_filter.mp he
      exact hn (ite_eq_left hm)
    simp [he, degree, mul_nonneg hζ]
  · intro e _
    simp [degree, mul_nonneg hζ]

private theorem prob_fullDemand (Q F : Finset (Finset V)) (lam : ℕ) (p : ℝ) :
    Bernoulli.prob Q p (Decomposes F ∅ (fullDemand F lam)) = Bernoulli.prob Q p (Solvable F lam) := by
  apply Bernoulli.prob_congr
  intro H _
  simp +contextual [Decomposes, Solvable, fullDemand]

theorem ordinary_full_divisible {q r n lam : ℕ} (h : Admissible q r lam n) :
    OrdinaryDivisible q r n (fullDemand (ordinary n r) lam) := by
  intro i hi I hI
  have card := mem_ordinary.mp hI
  have hs : ∀ e ∈ star (ordinary n r) I, fullDemand (ordinary n r) lam e = lam :=
    fun _ he => ite_eq_left (Finset.mem_filter.mp he).1
  rw [Finset.sum_const_nat hs, card_ordinary_star _ (by omega), card, Nat.mul_comm]
  exact h i hi

theorem partite_down {q n : ℕ} (e : Finset (Fin q × Fin n))
    (he : e ∈ partite q n e.card) (t : Finset (Fin q × Fin n)) (ht : t ⊆ e) :
    t ∈ partite q n t.card :=
  mem_partite.mpr ⟨rfl, Finset.card_image_of_injOn
    ((Finset.injOn_of_card_image_eq (mem_partite.mp he).2).mono ht)⟩

theorem partite_full_balanced (q r n lam : ℕ) :
    Balanced q r n (fullDemand (partite q n r) lam) := by
  intro i _ I hI S hS T hT hs ht
  have hinj := Finset.injOn_of_card_image_eq ((mem_partite.mp hI).2.trans (mem_partite.mp hI).1.symm)
  have proj (S : Finset (Fin q)) (hS : S ∈ ordinary q r) (hs : I.image Prod.fst ⊆ S) :
      projection (fullDemand (partite q n r) lam) S I = n^(r-i) * lam := by
    have hc := mem_ordinary.mp hS
    unfold projection
    rw [Finset.sum_const_nat (m := lam) (fun e he => ?_), card_partite_star_fixed_parts S I hs hinj,
      hc, (mem_partite.mp hI).1]
    apply ite_eq_left
    have hmem := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
    rwa [hc] at hmem
  exact (proj S hS hs).trans (proj T hT ht).symm

/-- CONDITIONAL complete ordinary host at the exact rate of the robust theorem. -/
theorem ordinary_complete {q r lam : ℕ} (hr : 1 ≤ r) (_hrq : r < q) (hrob : OrdinaryInput q r lam)
    {a slack : ℝ} (ha : 0 < a) (hslack : 0 < slack) :
    ∃ N : ℕ, ∀ n ≥ N, Admissible q r lam n →
      1 - Real.exp (-a * Real.log n) ≤ ordinaryProb q r lam n
        (rate (q-r) n (q-r).factorial (r+a+slack)) := by
  obtain ⟨ζ, hζ, N, hN⟩ := hrob a slack ha hslack
  refine ⟨N, fun n hn hadm => ?_⟩
  have inst := complete_instance (ordinary n) {Finset.univ} (q := q) (n := n) (lam := lam) hζ.le hr
    (by simp) (fun _ _ h => mem_ordinary.mp h) (by simp)
  exact (hN n hn _ _ _ inst (ordinary_full_divisible hadm)).trans_eq (prob_fullDemand ..)

/-- CONDITIONAL complete partite host with every transversal r-type. -/
theorem partite_complete {q r lam : ℕ} (hr : 1 ≤ r) (_hrq : r < q) (hrob : PartiteInput q r lam)
    {a slack : ℝ} (ha : 0 < a) (hslack : 0 < slack) :
    ∃ N : ℕ, ∀ n ≥ N, 1 - Real.exp (-a * Real.log n) ≤ partiteProb q r lam n
      (rate (q-r) n 1 (r+a+slack)) := by
  obtain ⟨ζ, hζ, N, hN⟩ := hrob a slack ha hslack
  refine ⟨N, fun n hn => ?_⟩
  have inst := complete_instance (partite q n) (partClasses q n) (q := q) (n := n) (lam := lam)
    hζ.le hr (by simp) (fun _ _ h => (mem_partite.mp h).1) partite_down
  exact (hN n hn _ _ _ inst (partite_full_balanced q r n lam)).trans_eq (prob_fullDemand ..)

end DesignThresholds.Robust
