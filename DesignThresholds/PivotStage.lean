module

public import DesignThresholds.PivotDomains
public import DesignThresholds.PivotInduction

@[expose] public section

/-! Local consequences of the precover data and the accumulated ordinary
packing, with constants uniform in the pivot and the execution history. -/
noncomputable section
open scoped Classical
namespace DesignThresholds.Precover
open Finset
variable {n : ℕ}

def residual (F : Restrictions n) (m : Finset (Fin n)→ℕ) (e : Finset (Fin n)) :=
  m e-degree F.used e

/-- The initial host and the finite invariants shared by every good prefix. -/
structure Stage (q r lam : ℕ) (γ : ℝ) (O : Set (Finset (Fin n)))
    (initial : Finset (Fin n)→ℕ) (F : Restrictions n) : Prop where
  host : Robust.Instance (ordinary n) {univ} q r lam n γ O initial F.original
  divisible : Robust.OrdinaryDivisible q r n initial
  specialRank : F.special⊆ordinary n r
  pastRank : ∀ P∈F.past,P.card≤r
  pastDegree : ∀ C : Finset (Fin n), (degree (F.past.filter (fun P => P.card=C.card+1)) C:ℝ)≤γ^(r+1)*n
  specialDegree : ∀ C : Finset (Fin n), C.card+1=r → (degree F.special C:ℝ)≤2*γ*n
  blocks : F.used⊆ordinary n q
  fit : ∀ E∈ordinary n r,degree F.used E≤ initial E
  budget : ∀ T : Finset (Fin n), T.card<r → Clean O r F.past T → (degree F.used T:ℝ)≤(γ*n)^(r-T.card)

def exclusionCoeff (q r : ℕ) : ℝ :=
  2+(r+1:ℕ)*(2:ℝ)^r*(5+(q.choose r:ℝ)+2*(2:ℝ)^q)

def extensionCoeff (q r : ℕ) : ℝ := (2:ℝ)^r*2+(1+(q.choose r:ℝ))

namespace Stage
variable {q r lam : ℕ} {γ : ℝ} {O : Set (Finset (Fin n))} {initial : Finset (Fin n)→ℕ}
    {F : Restrictions n} (st : Stage q r lam γ O initial F)
include st

theorem defect_bound (C : Finset (Fin n)) (sr : C.card+1=r) (good : Clean O r F.past C) :
    (degree (Robust.defects O (ordinary n r) (residual F initial) lam) C:ℝ)≤(1+(q.choose r:ℝ))*γ*n := by
  have spent := st.budget C (by omega) good
  rw [show r-C.card=1 by omega,pow_one] at spent
  have est := clean_residual_defects O F.used st.blocks initial C
    (st.host.sparse C (mem_ordinary.mpr (by omega))) spent
  exact est.trans_eq (by ring)

theorem exclusion_bound (rq : r<q) (hg : 0<γ) (unit : γ≤1) (hn : 1≤n) (large : (lam:ℝ)≤γ*n)
    {S E : Finset (Fin n)} (er : E.card=r) (se : S⊆E) (good : Clean O r F.past E) :
    (degree (F.forbidden O q r lam γ (residual F initial) S) E:ℝ)≤
      exclusionCoeff q r*γ*(n:ℝ)^(q-r) := by
  have h := F.forbidden_degree hg unit (pow_nonneg hg.le (r+1))
    (mul_nonneg (by positivity) hg.le) (mul_nonneg (by norm_num) hg.le) (by omega)
    st.host (residual F initial) st.specialRank st.pastRank st.pastDegree st.specialDegree st.defect_bound
    st.blocks (fun E hE => (st.fit E hE).trans (st.host.bounded _)) st.budget er se good
  have eta : γ^(r+1)≤γ := by simpa using pow_le_pow_of_le_one hg.le unit (by omega : 1≤r+1)
  have N : (n:ℝ)≤(n:ℝ)^(q-r) :=
    le_self_pow₀ (by exact_mod_cast hn) (by omega)
  have lamBound := large.trans (mul_le_mul_of_nonneg_left N hg.le)
  apply h.trans
  calc _ ≤ γ*(n:ℝ)^(q-r) + (γ+(r+1:ℕ)*(2:ℝ)^r*
      (γ+γ+(1+(q.choose r:ℝ))*γ+2*γ+2*(2:ℝ)^q*γ))*(n:ℝ)^(q-r) := by gcongr
       _ = _ := by simp only [exclusionCoeff,Nat.cast_add,Nat.cast_one]; ring

/-- Every local hypothesis of the actual lower-rank ordinary link. No
forbidden degree or residual defect estimate is supplied as a hypothesis. -/
theorem link_instance (rq : r<q) (hg : 0<γ) (unit : γ≤1) (hn : 1≤n) (large : (lam:ℝ)≤γ*n)
    (S : Finset (Fin n)) (sr : S.card<r) (current : Clean O r F.past S)
    (positive : ∀ E, S⊆E → residual F initial E≠0 → E.card=r ∧ Clean O r F.past E)
    {ζ : ℝ} (hz : 0≤ζ) (extTol : extensionCoeff q r*γ*n≤ζ*(n-S.card:ℕ))
    (forbTol : exclusionCoeff q r*γ*(n:ℝ)^(q-r)≤ζ*(n-S.card:ℕ)^(q-r)) :
    Robust.Instance (ordinary (n-S.card)) {univ} (q-S.card) (r-S.card) lam (n-S.card) ζ
      (linkGood O r F.past S) (fun e => residual F initial (lift S e))
      (F.linkForbidden O q r lam γ (residual F initial) S) := by
  let η := γ^(r+1)
  have eta : η≤γ := by dsimp [η]; simpa using pow_le_pow_of_le_one hg.le unit (by omega : 1≤r+1)
  apply clean_link_instance S sr current _ (fun e => (Nat.sub_le ..).trans (st.host.bounded e))
    positive (b:=γ*n) (p:=η*n) (d:=(1+q.choose r:ℝ)*γ*n)
    (by positivity) (by dsimp [η]; positivity) (by positivity)
    (fun C hC sz => st.host.extensions C hC sz _ (mem_singleton_self _)) st.pastDegree st.defect_bound
  · apply le_trans _ extTol
    calc _ ≤ 2^r*(γ*n+γ*n)+(1+(q.choose r:ℝ))*γ*n := by gcongr
         _ = _ := by dsimp [extensionCoeff]; ring
  · exact filter_subset ..
  · intro e he
    rw [F.link_forbidden_degree O γ _ S (by omega),show q-S.card-(r-S.card)=q-r by omega]
    have rank : (lift S e).card=r := by rw [lift_card,mem_ordinary.mp he]; omega
    by_cases pos : residual F initial (lift S e)=0
    · rw [F.zero_degree O γ _ rank (base_subset ..) pos,Nat.cast_zero]; positivity
    · exact (st.exclusion_bound rq hg unit hn large rank (base_subset ..) (positive _ (base_subset ..) pos).2).trans forbTol

end Stage
/-- CONDITIONAL on Theorem 2 only at the strictly lower parameters. The
probability here is on the entire assigned physical domain at the given
history, and all chosen blocks pass the actual side and saturation tests. -/
theorem physical_lower_rank {q r j lam : ℕ} (jr : j<r) (rq : r<q)
    (inductionInput : Robust.OrdinaryInput (q-j) (r-j) lam)
    {a ψ : ℝ} (ha : 0<a) (hψ : 0<ψ) :
    ∃ ζ : ℝ, 0<ζ ∧ ∃ N : ℕ, ∀ n≥N, ∀ (O : Set (Finset (Fin n))) (initial : Finset (Fin n)→ℕ)
      (F : Restrictions n) (γ : ℝ) (S : Finset (Fin n)), S.card=j →
      Stage q r lam γ O initial F → 0<γ → γ≤1 → (lam:ℝ)≤γ*n →
      extensionCoeff q r*γ*n≤ζ*(n-S.card:ℕ) →
      exclusionCoeff q r*γ*(n:ℝ)^(q-r)≤ζ*(n-S.card:ℕ)^(q-r) →
      Clean O r F.past S →
      (∀ E, S⊆E → residual F initial E≠0 → E.card=r ∧ Clean O r F.past E) →
      ∀ p : ℝ, 0≤p → p≤1 → rate (q-r) n (q-r).factorial (r+a+ψ)≤p →
      1-Real.exp ((a+j+ψ/4)*Real.log 2)*Real.exp (-(a+j+ψ/4)*Real.log n) ≤
        Bernoulli.prob (F.domain q S) p (fun H =>
          ∃ Y⊆H, (∀ t∈Y,t∈ordinary n q ∧ S⊆t ∧ F.usable O r lam γ (residual F initial) S t) ∧
            (∀ e∈ordinary n r,S⊆e → degree Y e=residual F initial e) ∧
            (∀ e∈ordinary n r,degree Y e≤residual F initial e)) := by
  obtain ⟨ζ,hζ,N,localStep⟩ := lower_rank_pivot jr rq inductionInput ha hψ
  refine ⟨ζ,hζ,max N 1,?_⟩
  intro n hn O initial F γ S sz st hg unit large extTol forbTol current support p hp hp' rate
  subst j
  let m := residual F initial
  have sq : S.card≤q := by omega
  have inst := st.link_instance rq hg unit (by omega) large S jr current support hζ.le extTol forbTol
  have link := localStep n (by omega) S rfl _ m (F.linkPool q r m S) (F.linkForbidden O q r lam γ m S)
    (Robust.ordinaryDivisible_sub_degree st.divisible st.blocks st.fit)
    (fun e => (Nat.sub_le ..).trans (st.host.bounded e)) inst (filter_subset ..)
    (fun t ht h => F.outside_pool O γ m S sq ht h)
    (fun Q hQ f hf rank side => (F.usable_side (F.usable_pool sq hQ) hf rank side).1) p rate hp'
  exact link.trans (F.restore_domain O γ m S sq hp hp')

end DesignThresholds.Precover
