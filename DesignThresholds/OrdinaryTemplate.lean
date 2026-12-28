module

public import DesignThresholds.LocalAbsorber
public import RefinedAbsorption.Faithful2024.Section1

@[expose] public section

/-! Ordinary abstract template, using the refined omni-absorber of Delcourt and Postle. -/
namespace DesignThresholds.Template
open Filter RefinedAbsorption RefinedAbsorption.Faithful2024

/-- Convert the actual refined omni-absorber theorem to the finite-set
language of the ordinary physical templates. This is valid for every dense
host, so the same adapter also allows exclusions on old vertices. -/
theorem ordinary_dense_omni (q r : ℕ) (hr : 1≤r) (rq : r<q) :
    ∃ B : ℕ, 1≤B ∧ ∃ β : ℝ, 0<β ∧ DenseOrdinaryOmni q r B β := by
  classical
  obtain ⟨B,b,β,positive,_,dp⟩ := theorem_1_7_fin q r hr rq
  refine ⟨B,b,β,positive,?_⟩
  intro n host X D rankG subX hD dense sparse small
  let G : HGraph (Fin n) := ⟨Finset.univ,host⟩
  let R : HGraph (Fin n) := ⟨Finset.univ,X⟩
  have maxReserve : (R.maxDeg r:ℝ)≤D := maxDeg_le_of hr R hD sparse
  obtain ⟨A,blocks,QA,omni,refined,sub,cap⟩ := dp n G R rfl
    (fun f hf => ⟨mem_ordinary.mp (rankG hf),Finset.subset_univ _⟩) (fun S _ sz => dense S sz)
    ⟨rfl,subX⟩ (maxReserve.trans small)
  have pool : A.edges ⊆ ordinary n r := sub.2.trans rankG
  have dom : A.verts=Finset.univ := omni.verts_eq.symm
  refine ⟨A.edges,blocks,?_,sub.2,?_⟩
  · refine ⟨subX.trans rankG,omni.disjoint,pool,fun Q hQ => mem_ordinary.mpr (omni.family Q hQ).1,
      fun Q hQ => (omni.family Q hQ).2,refined,omni.oneX,?_⟩
    intro L hL div
    have admiss : IsDivisible q r L := by
      intro S hs
      have d := div S.card hs S (mem_ordinary.mpr rfl)
      rw [indicator_incidence L (hL.trans (subX.trans rankG)) S] at d
      exact d
    obtain ⟨_,sep,cov⟩ := omni.decomp L hL admiss
    refine ⟨QA L,omni.sub L hL admiss,?_,cov⟩
    intro a ha b hb f fa fb
    exact Classical.byContradiction (fun neq => Finset.disjoint_left.mp (sep a ha b hb neq) fa fb)
  · intro S sz
    apply ((le_maxDeg hr A dom S sz).trans cap).trans
    exact mul_le_mul_of_nonneg_left (max_le_max maxReserve (le_refl _)) (Nat.cast_nonneg B)

/-- Before physical holes are imposed, one fixed candidate family serves
every admissible leftover, with the ordinary choice τ=ε. -/
theorem ordinary_abstract_template (q r : ℕ) (hr : 1≤r) (rq : r<q) :
    ∃ B : ℕ, 1≤B ∧ ∃ δ₀ : ℝ, 0<δ₀ ∧ ∀ ε : ℝ, 0<ε → ε≤δ₀ →
    ∀ᶠ n : ℕ in atTop, ∀ X⊆ordinary n r,
      (∀ S : Finset (Fin n), S.card+1=r → (degree X S:ℝ)≤ε*n) →
      ∃ Y blocks : Finset (Finset (Fin n)), AbstractOrdinary q r B X Y blocks ∧
        (∀ S : Finset (Fin n), S.card+1=r → (degree Y S:ℝ)≤B*ε*n) ∧
        ∀ S : Finset (Fin n), S.card+1=r →
          (degree (X∪Y) S:ℝ)≤((B:ℝ)+1)*ε*n ∧ (degree blocks S:ℝ)≤((B:ℝ)+1)*B*ε*n := by
  obtain ⟨B,b,β,hβ,dp⟩ := ordinary_dense_omni q r hr rq
  refine ⟨B,b,1/B,by have : 0<(B:ℝ) := Nat.cast_pos.mpr (by omega); positivity,?_⟩
  intro ε he small
  exact abstract_ordinary_of_dense hr rq.le hβ dp he small

/-- For fixed q,r,h one bounded ambient order supplies both rooted states for
every divisible H on at most h old vertices, including padded isolated labels. -/
theorem ordinary_two_states (q r h : ℕ) (hr : 1 ≤ r) (rq : r < q) :
    ∃ n : ℕ, h≤n ∧ ∀ (old : Finset (Fin n)), old.card≤h →
      ∀ H⊆old.powersetCard r, Robust.OrdinaryDivisible q r n (fun f => if f∈H then 1 else 0) →
      ∃ extra on off, TwoStates q r old H extra on off := by
  obtain ⟨B,b,β,hβ,dp⟩ := ordinary_dense_omni q r hr rq
  exact two_states_of_dense b hβ dp h

end DesignThresholds.Template
