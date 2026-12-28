module

public import DesignThresholds.Shared.GreedyDrift
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Permutation
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

/-! The ordered greedy matching experiment in §5 counts unordered matchings.
The experiment stops on an empty live set or after the requested number of picks. -/
noncomputable section
namespace DesignThresholds.Shared.Greedy

variable {E V : Type*} [DecidableEq E] [DecidableEq V] (bd : E → Finset V)

/-- Live edges after the listed choices in chronological order. -/
def remaining (H : Finset E) : List E → Finset E
  | [] => H
  | e :: l => remaining (afterPick bd H e) l

/-- A legal history always picks a currently available edge. -/
def legal (H : Finset E) : List E → Prop
  | [] => True
  | e :: l => e ∈ H ∧ legal (afterPick bd H e) l

/-- Probability of following the specified prefix under uniform available-edge sampling. -/
def historyWeight (H : Finset E) : List E → ℝ
  | [] => 1
  | e :: l => if e ∈ H then (H.card : ℝ)⁻¹ * historyWeight (afterPick bd H e) l else 0

/-- All outcomes of the stopped experiment. A short outcome has no available next edge. -/
def histories (H : Finset E) : ℕ → Finset (List E)
  | 0 => {[]}
  | u + 1 => if H.Nonempty then H.biUnion (fun e =>
      (histories (afterPick bd H e) u).image (List.cons e)) else {[]}

theorem historyWeight_nonneg (H : Finset E) (l : List E) : 0 ≤ historyWeight bd H l := by
  induction l generalizing H with
  | nil => simp [historyWeight]
  | cons e l ih =>
    simp only [historyWeight]
    split_ifs
    · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (ih _)
    · exact le_rfl

/-- The mass includes early stops, so it is exactly one even for an empty host. -/
theorem sum_historyWeight (H : Finset E) (u : ℕ) :
    ∑ l ∈ histories bd H u, historyWeight bd H l = 1 := by
  classical
  induction u generalizing H with
  | zero => simp [histories, historyWeight]
  | succ u ih =>
    by_cases live : H.Nonempty
    · rw [histories, ite_eq_left live, Finset.sum_biUnion]
      · have group (e : E) (he : e ∈ H) :
            ∑ l ∈ (histories bd (afterPick bd H e) u).image (List.cons e), historyWeight bd H l =
              (H.card : ℝ)⁻¹ := by
          rw [Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2)]
          simp only [historyWeight, ite_eq_left he, ← Finset.mul_sum, ih, mul_one]
        rw [Finset.sum_congr rfl group]
        simp [nsmul_eq_mul, live.card_pos.ne']
      · intro e _ f _ hef
        apply Finset.disjoint_left.mpr
        intro l he hf
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨b, _, eq⟩ := Finset.mem_image.mp hf
        exact hef (List.cons.inj eq).1.symm
    · simp [histories, live, historyWeight]

theorem legal_of_mem {H : Finset E} {u : ℕ} {l : List E} (h : l ∈ histories bd H u) :
    legal bd H l := by
  induction u generalizing H l with
  | zero =>
    have eq : l = [] := by simpa [histories] using h
    subst l
    trivial
  | succ u ih =>
    by_cases live : H.Nonempty
    · rw [histories, ite_eq_left live] at h
      obtain ⟨e, he, hl⟩ := Finset.mem_biUnion.mp h
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hl
      exact ⟨he, ih ha⟩
    · have eq : l = [] := by simpa [histories, live] using h
      subst l
      trivial

/-- Nonempty boundaries prevent selecting the same physical edge twice. -/
theorem legal_matching {H : Finset E} {l : List E} (h : legal bd H l)
    (occupied : ∀ e ∈ H, (bd e).Nonempty) :
    l.toFinset ⊆ H ∧ l.Nodup ∧ Matching bd l.toFinset := by
  induction l generalizing H with
  | nil => simp [Matching]
  | cons e l ih =>
    obtain ⟨he, hl⟩ := h
    obtain ⟨hs, nd, mt⟩ := ih hl (fun f hf => occupied f (Finset.mem_filter.mp hf).1)
    have dis (f : E) (hf : f ∈ l.toFinset) : Disjoint (bd f) (bd e) := (Finset.mem_filter.mp (hs hf)).2
    have hn : e ∉ l := by
      intro hx
      obtain ⟨v, hv⟩ := occupied e he
      exact Finset.disjoint_left.mp (dis e (List.mem_toFinset.mpr hx)) hv hv
    rw [List.toFinset_cons]
    refine ⟨Finset.insert_subset he (hs.trans (Finset.filter_subset _ _)),
      List.nodup_cons.mpr ⟨hn, nd⟩, ?_⟩
    intro f hf g hg v hv hw
    rcases Finset.mem_insert.mp hf with rf | hfl <;> rcases Finset.mem_insert.mp hg with rg | hgl
    · exact rf.trans rg.symm
    · exact False.elim (Finset.disjoint_left.mp (dis g hgl) hw (rf ▸ hv))
    · exact False.elim (Finset.disjoint_left.mp (dis f hfl) hv (rg ▸ hw))
    · exact mt hfl hgl hv hw

/-- Bounding each live choice count below bounds the probability of this history above. -/
theorem weight_mul_branching {H : Finset E} {l : List E} (h : legal bd H l) (b : ℕ → ℝ)
    (hn : ∀ j < l.length, 0 ≤ b j)
    (branch : ∀ j < l.length, b j ≤ (remaining bd H (l.take j)).card) :
    historyWeight bd H l * (∏ j ∈ Finset.range l.length, b j) ≤ 1 := by
  induction l generalizing H b with
  | nil => simp [historyWeight]
  | cons e l ih =>
    obtain ⟨he, hl⟩ := h
    have bound := ih hl (fun j => b (j+1)) (fun j hj => hn _ (by simp; omega))
      (fun j hj => by simpa [remaining] using branch (j+1) (by simp; omega))
    have h0 : b 0 ≤ H.card := by simpa [remaining] using branch 0 (by simp)
    have hc : 0 < (H.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨e, he⟩)
    have ratio : (H.card : ℝ)⁻¹ * b 0 ≤ 1 := by
      rw [mul_comm, ← div_eq_mul_inv, div_le_one hc]
      exact h0
    rw [List.length_cons, Finset.prod_range_succ', historyWeight, ite_eq_left he]
    calc
      _ = ((H.card : ℝ)⁻¹ * b 0) * (historyWeight bd (afterPick bd H e) l *
        (∏ j ∈ Finset.range l.length, b (j+1))) := by ac_rfl
      _ ≤ 1 := (mul_le_mul_of_nonneg_left bound (mul_nonneg (inv_nonneg.mpr hc.le)
        (hn 0 (by simp)))).trans (by simpa using ratio)

private theorem orders_le_factorial (A : Finset (List E)) (u : ℕ)
    (lengths : ∀ l ∈ A, l.length = u) (nd : ∀ l ∈ A, l.Nodup) :
    A.card ≤ u.factorial * (A.image List.toFinset).card := by
  apply Finset.card_le_mul_card_image
  intro M hm
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
  have sub : A.filter (fun l => l.toFinset = p.toFinset) ⊆ p.permutations.toFinset := by
    intro l hl
    obtain ⟨hA, eq⟩ := Finset.mem_filter.mp hl
    exact List.mem_toFinset.mpr (List.mem_permutations.mpr
      (List.perm_of_nodup_nodup_toFinset_eq (nd l hA) (nd p hp) eq))
  exact (Finset.card_le_card sub).trans ((List.toFinset_card_le (l := p.permutations)).trans_eq
    (by rw [List.length_permutations, lengths p hp]))

/-- Finite path-to-count inequality. Each good path lasts u steps and meets the given
branching bound at each prefix. The family consists of the actual matchings obtained by
forgetting order. No lower bound on good mass or on live degrees is assumed elsewhere. -/
theorem matching_count {H : Finset E} {u : ℕ} (A : Finset (List E))
    (good : A ⊆ histories bd H u) (lengths : ∀ l ∈ A, l.length = u)
    (occupied : ∀ e ∈ H, (bd e).Nonempty) (b : ℕ → ℝ) (hn : ∀ j < u, 0 ≤ b j)
    (branch : ∀ l ∈ A, ∀ j < u, b j ≤ (remaining bd H (l.take j)).card)
    {η : ℝ} (mass : η ≤ ∑ l ∈ A, historyWeight bd H l) :
    let F := A.image List.toFinset
    (∀ M ∈ F, M ⊆ H ∧ M.card = u ∧ Matching bd M) ∧
      η * (∏ j ∈ Finset.range u, b j) ≤ u.factorial * (F.card : ℝ) := by
  classical
  have legal' (l : List E) (hl : l ∈ A) := legal_of_mem bd (good hl)
  have geom (l : List E) (hl : l ∈ A) := legal_matching bd (legal' l hl) occupied
  constructor
  · intro M hM
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hM
    exact ⟨(geom l hl).1, (List.toFinset_card_of_nodup (geom l hl).2.1).trans (lengths l hl),
      (geom l hl).2.2⟩
  · have per (l : List E) (hl : l ∈ A) :=
      weight_mul_branching bd (legal' l hl) b (by rwa [lengths l hl])
        (by rw [lengths l hl]; exact branch l hl)
    have hprod := Finset.prod_nonneg (fun j (hj : j ∈ Finset.range u) => hn j (Finset.mem_range.mp hj))
    apply (mul_le_mul_of_nonneg_right mass hprod).trans
    rw [Finset.sum_mul]
    have count : (A.card : ℝ) ≤ u.factorial * ((A.image List.toFinset).card : ℝ) := by
      exact_mod_cast orders_le_factorial A u lengths (fun l hl => (geom l hl).2.1)
    apply le_trans _ count
    calc
      _ ≤ ∑ _ ∈ A, (1:ℝ) := Finset.sum_le_sum (fun l hl => by simpa [lengths l hl] using per l hl)
      _ = _ := by simp

end DesignThresholds.Shared.Greedy
