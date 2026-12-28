module

public import DesignThresholds.PatternConcentration
public import DesignThresholds.PatternLoads

@[expose] public section

/-! Named-position versions of the two reserve estimates of Lemma 9.
The ambient universe may contain just the transversal faces of a partite host. -/
noncomputable section
namespace DesignThresholds.Pattern
variable {P V : Type*} [DecidableEq P] [DecidableEq V] [Fintype P] [Fintype V]

/-- Deviation for some choice of the two membership tests on fixed positions. -/
def twoTestFailure (A : Finset (P → V)) (pattern : Finset (Finset P))
    (S T : Finset P) (p z : ℝ) (H : Finset (Finset V)) : Prop :=
    ∃ X : Finset (S → V), ∃ Y : Finset (T → V),
      let tested := A.filter (fun f => (fun i : S => f i) ∈ X ∧ (fun i : T => f i) ∈ Y)
      z ≤ |(count tested (requirements pattern) H : ℝ) - p^pattern.card*tested.card|

/-- Unrooted two-test bound with the number of tests, face-load envelope and
physical face count all explicit. A may be any subfamily of injective labelled
assignments, so constraints on the parts are permitted. -/
theorem unrooted_two_tests (Q : Finset (Finset V)) (A : Finset (P → V))
    (pattern : Finset (Finset P)) (S T : Finset P) {r : ℕ}
    (shape : ∀ R ∈ pattern, R.card = r) (rank : ∀ e ∈ Q, e.card = r)
    (inj : ∀ f ∈ A, Function.Injective f) (inside : ∀ f ∈ A, requirements pattern f ⊆ Q)
    {p t z : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : 0 ≤ t)
    (tilt : t * (pattern.card * (r^r * (Fintype.card V)^(Fintype.card P-r)) : ℕ) ≤ 1) :
    let n := Fintype.card V
    let Δ : ℝ := (pattern.card * (r^r * n^(Fintype.card P-r)) : ℕ)
    Bernoulli.prob Q p (twoTestFailure A pattern S T p z) ≤
      (2:ℝ)^(n^S.card+n^T.card) * (2*Real.exp ((Q.card:ℝ)*(t*Δ)^2 - t*z)) := by
  classical
  let Δ : ℝ := (pattern.card * (r^r * (Fintype.card V)^(Fintype.card P-r)) : ℕ)
  have bound := two_tests (z := z) Q A (requirements pattern)
    (Finset.univ : Finset (S → V)) (Finset.univ : Finset (T → V))
    (fun f (i:S) => f i) (fun f (i:T) => f i) (fun _ => Δ) hp hp' ht inside
    (fun f hf => card_requirements pattern f (inj f hf))
    (fun e he => Nat.cast_le.mpr (unrooted_load A pattern shape e (rank e he))) (fun _ _ => tilt)
  simpa [Δ,nsmul_eq_mul] using! bound

/-- The sum of all per-face loads counts incident assignment/face pairs.
This avoids summing over the different numbers of free labels in a rooted face. -/
theorem sum_load {A E : Type*} [DecidableEq E] (host : Finset E) (words : Finset A)
    (req : A → Finset E) {l : ℕ} (size : ∀ a ∈ words, (req a).card ≤ l) :
    ∑ e ∈ host, (words.filter (e ∈ req ·)).card ≤ words.card*l := by
  classical
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _a ∈ words, l := by
      apply Finset.sum_le_sum
      intro a ha
      rw [← Finset.card_filter]
      exact (Finset.card_le_card (fun e he => (Finset.mem_filter.mp he).2)).trans (size a ha)
    _ = _ := by simp

/-- Testing one required face of a rooted placement fixes at least one of
the free positions to one of at most r labels. -/
theorem rooted_max_load {I : Type*} (A : Finset (P → V)) (idx : Finset I)
    (fixed : I → Finset V) (free : I → Finset P) (pos : ∀ i ∈ idx, (free i).Nonempty)
    (e : Finset V) :
    (A.filter (fun f => e ∈ rootedRequirements idx fixed free f)).card ≤
      idx.card*(e.card*(Fintype.card V)^(Fintype.card P-1)) := by
  classical
  let hit (i : I) := A.filter (fun f => fixed i ∪ (free i).image f = e)
  have sub : A.filter (fun f => e ∈ rootedRequirements idx fixed free f) ⊆ idx.biUnion hit := by
    intro f hf
    obtain ⟨hf,he⟩ := Finset.mem_filter.mp hf
    obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp he
    exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨hf,eq⟩⟩
  apply (Finset.card_le_card sub).trans (Finset.card_biUnion_le_card_mul _ _ _ ?_)
  intro i hi
  obtain ⟨v,hv⟩ := pos i hi
  have h := assignments_bound (hit i) {v} e (by
    intro f hf x hx
    obtain rfl := Finset.mem_singleton.mp hx
    exact (Finset.mem_filter.mp hf).2 ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem f hv))
  simpa using h

/-- Concentration for a fixed root with the squared loads controlled by
(maximum load) times (total incidences). Each test through that root must
involve a variable. Actual tested assignments may have part constraints. -/
theorem rooted_estimate {I : Type*} (Q : Finset (Finset V)) (A : Finset (P → V)) (idx : Finset I)
    (fixed : I → Finset V) (free : I → Finset P) (pos : ∀ i ∈ idx, (free i).Nonempty)
    {r : ℕ} (rank : ∀ e ∈ Q, e.card = r)
    (inside : ∀ f ∈ A, rootedRequirements idx fixed free f ⊆ Q)
    (distinct : ∀ f ∈ A, (rootedRequirements idx fixed free f).card = idx.card)
    {p t z : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (ht : 0 ≤ t)
    (tilt : t * (idx.card*(r*(Fintype.card V)^(Fintype.card P-1)):ℕ) ≤ 1) :
    let req := rootedRequirements idx fixed free
    let Δ : ℝ := (idx.card*(r*(Fintype.card V)^(Fintype.card P-1)):ℕ)
    Bernoulli.prob Q p (fun H => z ≤ |(count A req H:ℝ) - p^idx.card*A.card|) ≤
      2*Real.exp (t^2*Δ*(A.card*idx.card:ℕ)-t*z) := by
  classical
  let req := rootedRequirements idx fixed free
  let load (e : Finset V) : ℕ := (A.filter (e ∈ req ·)).card
  let Δ : ℝ := (idx.card*(r*(Fintype.card V)^(Fintype.card P-1)):ℕ)
  have bound (e : Finset V) (he : e ∈ Q) : (load e:ℝ) ≤ Δ := by
    dsimp only [load,Δ,req]
    apply Nat.cast_le.mpr
    simpa [rank e he] using rooted_max_load A idx fixed free pos e
  have mgf := simultaneous (t := t) (z := z) Q A req ({()} : Finset Unit) (fun _ => A)
    (fun e => (load e:ℝ)) hp hp' ht (fun _ _ => Finset.Subset.rfl) inside distinct
    (fun _ _ => le_rfl) (fun e he => (mul_le_mul_of_nonneg_left (bound e he) ht).trans tilt)
  simp at mgf
  apply mgf.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr (sub_le_sub_right _ _)
  have total : ∑ e ∈ Q, (load e:ℝ) ≤ (A.card*idx.card:ℕ) := by
    exact_mod_cast sum_load Q A req (fun f hf => (distinct f hf).le)
  calc
    _ ≤ ∑ e ∈ Q, (t^2*Δ)*(load e:ℝ) := by
      apply Finset.sum_le_sum
      intro e he
      nlinarith only [mul_le_mul_of_nonneg_right (bound e he)
        (show 0 ≤ t^2*(load e:ℝ) by positivity)]
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left total
      dsimp [Δ]
      positivity

end DesignThresholds.Pattern
