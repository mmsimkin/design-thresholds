module

public import DesignThresholds.PivotInduction

@[expose] public section

/-! The final, rank-r pivot of the ordinary precover. A fixed exponential
tilt handles every demand multiplicity, including a marked face with one copy. -/
noncomputable section
namespace DesignThresholds.Bernoulli
variable {E : Type*} [DecidableEq E]

theorem count_moment (Q : Finset E) (p z : ℝ) :
    expect Q p (fun H => z^H.card) = (1-p+p*z)^Q.card := by
  induction Q using Finset.induction_on with
  | empty => simp [expect,weight]
  | insert e Q he ih =>
    rw [expect_insert he]
    have eq := expect_congr (Q := Q) p (X := fun H => z^(insert e H).card) (Y := fun H => z^H.card*z)
      (by intro H hH; rw [Finset.card_insert_of_notMem (fun hit => he (hH hit)),pow_succ])
    rw [eq,expect_mul_const,ih,Finset.card_insert_of_notMem he,pow_succ]
    ring

/-- For 0<z≤1, testing z^(number retained) bounds the probability
of fewer than λ hits at the scale exp(−(1−z)p|Q|), also for λ=0. -/
theorem underfull {p z : ℝ} (hp : 0≤p) (hp' : p≤1) (hz : 0<z) (hz' : z≤1)
    (Q : Finset E) (lam : ℕ) :
    prob Q p (fun H => H.card < lam) ≤ Real.exp (-(1-z)*(p*Q.card)) / z^lam := by
  have tail := event_bound Q hp hp' (fun H => H.card < lam) (fun H => z^H.card) (z^lam)
    (fun _ _ => by positivity) (fun H _ h => pow_le_pow_of_le_one hz.le hz' h.le)
  rw [count_moment] at tail
  apply (le_div_iff₀ (pow_pos hz _)).mpr
  rw [mul_comm]
  apply tail.trans
  rw [show -(1-z)*(p*(Q.card:ℝ)) = (Q.card:ℝ)*(-p*(1-z)) by ring,Real.exp_natCast_mul]
  apply pow_le_pow_left₀ (add_nonneg (sub_nonneg.mpr hp') (mul_nonneg hp hz.le))
  linarith [Real.add_one_le_exp (-p*(1-z))]

end DesignThresholds.Bernoulli

namespace DesignThresholds.Precover

/-- A terminal pivot can choose the requested number of distinct permitted
blocks from the sample. Its only through-pivot face is S. Any side face hit
in this batch has residual demand λ, and the entire batch has size at most λ. -/
theorem terminal_batch {V : Type*} [DecidableEq V] (S : Finset V) (q r lam : ℕ) (size : S.card=r)
    (m : Finset V → ℕ) (bounded : m S ≤ lam) (marked : Prop) [Decidable marked] (positive : marked → 0<m S)
    (A H : Finset (Finset V)) (legal : ∀ t∈A, t.card=q ∧ S⊆t)
    (side : ∀ t∈A, ∀ f⊆t, f.card=r → ¬ S⊆f → m f=lam)
    (hits : lam ≤ (H∩A).card) :
    ∃ Y ⊆ H∩A, (∀ t∈Y, t.card=q ∧ S⊆t) ∧ (∀ f, f.card=r → degree Y f ≤ m f) ∧
      degree Y S = Y.card ∧ m S - degree Y S = if marked then 1 else 0 := by
  classical
  let k := m S - (if marked then 1 else 0)
  obtain ⟨Y,chosen,count⟩ := Finset.exists_subset_card_eq
    ((Nat.sub_le ..).trans (bounded.trans hits) : k ≤ (H∩A).card)
  have inside : Y ⊆ A := chosen.trans Finset.inter_subset_right
  have deg : degree Y S = Y.card := by
    rw [degree,Finset.filter_eq_self.mpr (fun t ht => (legal t (inside ht)).2)]
  refine ⟨Y,chosen,fun t ht => legal t (inside ht),?_,deg,?_⟩
  · intro f hf
    by_cases eq : f=S
    · simpa only [eq,deg,count] using Nat.sub_le (m S) (if marked then 1 else 0)
    by_cases hit : ∃ t∈Y, f⊆t
    · obtain ⟨t,ht,sub⟩ := hit
      rw [side t (inside ht) f sub hf (fun h => eq (Finset.eq_of_subset_of_card_le h (hf.trans size.symm).le).symm)]
      exact (Finset.card_filter_le ..).trans (count.le.trans ((Nat.sub_le ..).trans bounded))
    · have empty : (Y.filter (f⊆·))=∅ := Finset.eq_empty_iff_forall_notMem.mpr
        (fun t ht => hit ⟨t,(Finset.mem_filter.mp ht).1,(Finset.mem_filter.mp ht).2⟩)
      simp [degree,empty]
  · rw [deg,count]
    by_cases h : marked
    · have := positive h
      simp only [ite_eq_left h]
      omega
    · simp [h]

/-- The sampler at a terminal pivot uses the real assigned pool. At a mean
of at least α log n, failure is at most C n^{-β} for every fixed 0<β<α.
The same bound applies when all actual demand is zero and to the marked case. -/
theorem terminal_pivot {α β : ℝ} (hβ : 0<β) (gap : β<α) (lam : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ {V : Type*} [DecidableEq V] (S : Finset V) (n q r : ℕ),
      1≤n → S.card=r → ∀ (m : Finset V → ℕ) (marked : Prop) [Decidable marked], m S≤lam →
      (marked → 0<m S) → ∀ (Q A : Finset (Finset V)), A ⊆ Q →
      (∀ t∈A, t.card=q ∧ S⊆t) →
      (∀ t∈A, ∀ f⊆t, f.card=r → ¬ S⊆f → m f=lam) →
      ∀ p : ℝ, 0≤p → p≤1 → α*Real.log n ≤ p*A.card →
        Bernoulli.prob Q p (fun H => ¬ ∃ Y ⊆ H∩A, (∀ t∈Y, t.card=q ∧ S⊆t) ∧
          (∀ f, f.card=r → degree Y f ≤ m f) ∧ degree Y S = Y.card ∧
          m S - degree Y S = if marked then 1 else 0) ≤ C*Real.exp (-β*Real.log n) := by
  classical
  let z := (α-β)/α
  have hα := hβ.trans gap
  have hz : 0<z := div_pos (sub_pos.mpr gap) hα
  have hz' : z≤1 := (div_le_one hα).mpr (by linarith)
  have coeff : (1-z)*α=β := by dsimp [z]; field_simp; ring
  refine ⟨1/z^lam,by positivity,?_⟩
  intro V _ S n q r _ rank m marked _ bounded positive Q A inside legal side p hp hp' mean
  calc
    _ ≤ Bernoulli.prob Q p (fun H => (H∩A).card<lam) := by
      apply Bernoulli.prob_mono_event hp hp'
      intro H _ failed
      by_contra! many
      exact failed (terminal_batch S q r lam rank m bounded marked positive A H legal side many)
    _ = Bernoulli.prob A p (fun H => H.card<lam) := Bernoulli.prob_inter Q A inside p (fun H => H.card<lam)
    _ ≤ Real.exp (-(1-z)*(p*A.card))/z^lam := Bernoulli.underfull hp hp' hz hz' A lam
    _ ≤ 1/z^lam*Real.exp (-β*Real.log n) := by
      rw [one_div,inv_mul_eq_div]
      apply div_le_div_of_nonneg_right _ (pow_nonneg hz.le lam)
      apply Real.exp_le_exp.mpr
      have mul := mul_le_mul_of_nonneg_left mean (sub_nonneg.mpr hz')
      rw [←mul_assoc,coeff] at mul
      linarith

end DesignThresholds.Precover
