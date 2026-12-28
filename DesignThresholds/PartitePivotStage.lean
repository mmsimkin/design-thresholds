module

public import DesignThresholds.PartitePivotDomains

@[expose] public section

/-! A lower-rank pivot on its actual unexposed partite domain, conditional
only on the strictly lower robust theorem and deterministic prefix invariants. -/
noncomputable section
open scoped Classical
namespace DesignThresholds.Precover.Partite
open Finset Cascade
variable {q r n j lam : ℕ} {γ : ℝ}

def residual (F : Restrictions q n) (m : Row q n→ℕ) (e : Row q n) := m e-degree F.used e
def extensionCoeff (q r : ℕ) : ℝ := (2:ℝ)^r*(q+1)+(1+(q.choose r:ℝ))

structure Stage (q r lam : ℕ) {n : ℕ} (γ : ℝ) (O : Set (Row q n)) (m : Row q n→ℕ) (F : Restrictions q n) : Prop where
  host : Robust.Instance (partite q n) (Robust.partClasses q n) q r lam n γ O m F.original
  balanced : Robust.Balanced q r n m
  specialRank : F.special⊆partite q n r
  pastRank : ∀P∈F.past,P.card≤r
  pastDegree : ∀T,extensionLoad F.past T≤γ*n
  specialDegree : ∀T,extensionLoad F.special T≤2*(γ*n)
  blocks : F.used⊆partite q n q
  fit : ∀e∈partite q n r,degree F.used e≤m e
  budget : ∀T,T.card<r → Survives (F.records r O) T → (degree F.used T:ℝ)≤(γ*n)^(r-T.card)

namespace Stage
variable {O : Set (Row q n)} {m : Row q n→ℕ} {F : Restrictions q n} (st : Stage q r lam γ O m F)

include st

theorem link_instance (jr : j<r) (rq : r<q) (gp : 0<γ) (unit : γ≤1) (np : 1≤n) (large : (lam:ℝ)≤γ*n)
    (S : Pivot q n j) (good : Survives (F.records r O) S.base)
    (positive : ∀ E,S.base⊆E → residual F m E≠0 → E∈partite q n r ∧ Survives (F.records r O) E)
    {ζ : ℝ} (extTol : extensionCoeff q r*γ≤ζ) (forbTol : Restrictions.exclusionCoeff q r*γ≤ζ) :
    Robust.Instance (partite (q-j) n) (Robust.partClasses (q-j) n) (q-j) (r-j) lam n ζ
      (S.linkGood r (F.records r O)) (fun e=>residual F m (S.lift e)) (F.linkForbidden r lam γ O (residual F m) S) := by
  have budget (R : Row q n) (rk : R∈partite q n (r-1)) (ok : Survives (F.records r O) R) :
      (degree F.used R:ℝ)≤γ*n := by
    have sz := (mem_partite.mp rk).1
    simpa only [show r-R.card=1 by omega,pow_one] using st.budget R (by omega) ok
  refine S.link_instance jr (F.records r O) good (residual F m) (fun E=>(Nat.sub_le ..).trans (st.host.bounded E)) positive
    (b:=((q:ℝ)+1)*(γ*n)) (d:=(1+(q.choose r:ℝ))*(γ*n)) (by positivity) (by positivity) ?_ ?_ ?_ (F.linkForbidden r lam γ O (residual F m) S) (filter_subset ..) ?_
  · intro T
    exact (Bulk.Partite.union_load _ _ T).trans ((add_le_add (Bulk.Partite.holes_load st.host gp.le T) (st.pastDegree T)).trans_eq (by ring))
  · intro R rank ok
    exact F.residual_defect_degree st.host st.blocks rank (budget R rank ok)
  · apply le_trans _ (mul_le_mul_of_nonneg_right extTol (Nat.cast_nonneg n));unfold extensionCoeff;ring_nf;rfl
  · intro e rank
    rw [F.link_forbidden_degree O γ _ S (by omega),show q-j-(r-j)=q-r by omega]
    have face : S.lift e∈partite q n r := by simpa only [Nat.add_sub_of_le jr.le] using S.lift_transversal.mpr rank
    by_cases zero : residual F m (S.lift e)=0
    · rw [F.zero_degree O _ (mem_partite.mp face).1 subset_union_left zero,Nat.cast_zero]
      have pos : 0≤ζ := le_trans (by dsimp [extensionCoeff];positivity) extTol
      positivity
    · apply (F.exclusion (by omega) rq gp unit np large st.host st.blocks st.fit st.pastRank st.specialRank
        st.pastDegree st.specialDegree st.budget face subset_union_left (positive _ subset_union_left zero).2).trans
      exact mul_le_mul_of_nonneg_right forbTol (by positivity)
end Stage

theorem physical_lower_rank (jr : j<r) (rq : r<q) (lower : Robust.PartiteInput (q-j) (r-j) lam)
    {a ψ : ℝ} (ap : 0<a) (pp : 0<ψ) :
    ∃ ζ>0,∃ N : ℕ,∀ n≥N,∀ (O : Set (Row q n)) (m : Row q n→ℕ) (F : Restrictions q n) (γ : ℝ)
      (S : Pivot q n j),Stage q r lam γ O m F → 0<γ → γ≤1 → (lam:ℝ)≤γ*n →
      extensionCoeff q r*γ≤ζ → Restrictions.exclusionCoeff q r*γ≤ζ → Survives (F.records r O) S.base →
      (∀E,S.base⊆E → residual F m E≠0 → E∈partite q n r ∧ Survives (F.records r O) E) →
      ∀p : ℝ,0≤p → p≤1 → rate (q-r) n 1 (r+a+ψ)≤p →
      1-Real.exp (-(a+j+ψ/4)*Real.log n) ≤ Bernoulli.prob (F.domain S.base) p (fun H =>
        ∃Y⊆H,(∀t∈Y,t∈partite q n q ∧ S.base⊆t ∧ ¬F.rejects r lam γ O (residual F m) S.base t) ∧
          (∀e∈partite q n r,S.base⊆e → degree Y e=residual F m e) ∧ ∀e∈partite q n r,degree Y e≤residual F m e) := by
  obtain ⟨ζ,zp,N,step⟩ := lower_rank_pivot jr rq lower ap pp
  refine ⟨ζ,zp,max N 1,?_⟩
  intro n hn O m F γ S st gp unit large extTol forbTol clean pos p hp hp' rate
  have robust := st.link_instance jr rq gp unit (by omega) large S clean pos extTol forbTol
  have jq : j≤q := by omega
  have bound := step n (by omega) S _ (residual F m) (F.linkPool r (residual F m) S) (F.linkForbidden r lam γ O (residual F m) S)
    (Robust.balanced_sub_degree st.balanced st.blocks st.fit) (fun e=>(Nat.sub_le ..).trans (st.host.bounded e))
    robust (filter_subset ..) (fun t ht => F.outside_pool O γ _ S jr.le jq ht)
    (fun Q hQ f hf sz side => (F.usable_side (F.usable_pool S jq hQ) hf sz side).1) p rate hp'
  exact bound.trans (F.restore_domain O γ _ S jq hp hp')
end DesignThresholds.Precover.Partite
