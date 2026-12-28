module

public import DesignThresholds.RankOneCore
public import DesignThresholds.BulkProduct

@[expose] public section

/-! Relabelling private alphabets in Appendix A.3. Pad the identified private
labels inside a common pool, then draw independent uniform permutations of the
pool in each part. Prescriptions use at most one label per part. -/
noncomputable section
namespace DesignThresholds.PartiteList.Sharing
open Finset
open scoped Classical
variable {ι O V : Type*} [Fintype ι] [Fintype V]

abbrev Draw (ι V : Type*) := ι → Equiv.Perm V
abbrev Test (ι O V : Type*) := ι → Option (O ⊕ V)

def relabel (s : Draw ι V) (b : ι → O ⊕ V) (i : ι) : O ⊕ V :=
  (b i).map id (s i)

def accepts {T : Type*} (t : Option T) (v : T) : Prop := ∀ w, t = some w → v = w

def fits (t : Test ι O V) (b : ι → O ⊕ V) : Prop := ∀ i, accepts (t i) (b i)

def agrees (t : Test ι O V) (b : ι → O ⊕ V) : Prop :=
  ∀ i u, t i = some (.inl u) → b i = .inl u

def fresh (t : Test ι O V) : Finset ι := univ.filter (fun i => ∃ v, t i = some (.inr v))

def partWeight (V : Type*) [Fintype V] := (Fintype.card (Equiv.Perm V) : ℝ)⁻¹

def weight (ι V : Type*) [Fintype ι] [Fintype V] (_ : Draw ι V) : ℝ := ∏ _i : ι, partWeight V

private theorem part_total : ∑ _p : Equiv.Perm V, partWeight V = 1 := by
  simp [partWeight,nsmul_eq_mul,Fintype.card_ne_zero]

theorem total : ∑ s : Draw ι V, weight ι V s = 1 := by
  change (∑ s : ι → Equiv.Perm V, ∏ i, (fun _ : Equiv.Perm V => partWeight V) (s i)) = 1
  rw [← Fintype.prod_sum (fun (_ : ι) (_ : Equiv.Perm V) => partWeight V)]
  simp only [part_total,prod_const_one]

private theorem uniform_point [Nonempty V] (v w : V) :
    ∑ p : Equiv.Perm V, (if p v = w then partWeight V else 0) ≤ (Fintype.card V : ℝ)⁻¹ := by
  let S := univ.filter (fun p : Equiv.Perm V => p v = w)
  have h := RankOne.bijection_probability (Equiv.refl V) Fintype.card_pos ({v} : Finset V) {w}
  have h' : (S.card:ℝ) ≤ Fintype.card (Equiv.Perm V) * (Fintype.card V:ℝ)⁻¹ := by
    simpa [S] using h
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  change (S.card:ℝ) * (Fintype.card (Equiv.Perm V) : ℝ)⁻¹ ≤ _
  exact (mul_le_mul_of_nonneg_right h' (by positivity)).trans_eq (by
    field_simp [Fintype.card_ne_zero])

private theorem factor [Nonempty V] (t : Option (O ⊕ V)) (v : O ⊕ V) :
    ∑ p : Equiv.Perm V, (if accepts t (v.map id p) then partWeight V else 0) ≤
      if ∃ w, t = some (.inr w) then (Fintype.card V : ℝ)⁻¹ else 1 := by
  rcases t with _ | (u|w)
  · simp [accepts,partWeight,Fintype.card_ne_zero]
  · cases v with
    | inl x =>
      by_cases h : x = u <;> simp [accepts,h,partWeight,Fintype.card_ne_zero]
    | inr x => simp [accepts]
  · cases v with
    | inl x => simp [accepts]
    | inr x => simpa [accepts] using uniform_point x w

/-- The independent permutations fix all current labels. A prescription of
s pool labels in distinct parts costs at most m⁻ˢ. -/
theorem chance [Nonempty V] (t : Test ι O V) (b : ι → O ⊕ V) :
    ∑ s : Draw ι V, (if fits t (relabel s b) then weight ι V s else 0) ≤
      if agrees t b then (Fintype.card V : ℝ)⁻¹^(fresh t).card else 0 := by
  by_cases yes : agrees t b
  · rw [ite_eq_left yes]
    have expand (s : Draw ι V) : (if fits t (relabel s b) then weight ι V s else 0) =
        ∏ i, if accepts (t i) ((b i).map id (s i)) then partWeight V else 0 := by
      rw [Fintype.prod_ite_zero]
      by_cases h : fits t (relabel s b)
      · exact (ite_eq_left h).trans (ite_eq_left h).symm
      · exact (ite_eq_right h).trans (ite_eq_right h).symm
    simp_rw [expand]
    rw [← Fintype.prod_sum (fun i (p : Equiv.Perm V) => if accepts (t i) ((b i).map id p) then partWeight V else 0)]
    have non (i : ι) : 0 ≤ ∑ p : Equiv.Perm V,
        (if accepts (t i) ((b i).map id p) then partWeight V else 0) :=
      sum_nonneg fun _ _ => by split <;> simp [partWeight]
    refine (prod_le_prod₀ (fun i _ => non i) (fun i _ => factor (t i) (b i))).trans_eq ?_
    simp [Finset.prod_ite,fresh]
  · rw [ite_eq_right yes]
    have miss (s : Draw ι V) : ¬ fits t (relabel s b) := by
      intro h
      apply yes
      intro i u p
      have eq := h i (.inl u) p
      cases v : b i with
      | inl x => simpa [relabel,v] using eq
      | inr x => simp [relabel,v] at eq
    simp [miss]

end DesignThresholds.PartiteList.Sharing
