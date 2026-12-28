module

public import DesignThresholds.PivotTerminalRate

@[expose] public section

/-! A single density and success bound work for all ordinary pivot ranks,
under the stated lower-rank induction hypothesis only. -/
noncomputable section
open Filter Topology
namespace DesignThresholds.Precover
open Finset

/-- The per-rank estimate on the fixed assigned domain. -/
def RankStep (q r j lam : ℕ) (a ψ γ C : ℝ) (n : ℕ) : Prop :=
  ∀ (F : Restrictions n) (O : Set (Finset (Fin n))) (initial : Finset (Fin n)→ℕ)
    (marked : Finset (Finset (Fin n))) (S : Finset (Fin n)), Stage q r lam γ O initial F →
    S.card=j → Clean O r F.past S → (S∈marked → 0<residual F initial S) →
    (∀ E, S⊆E → residual F initial E≠0 → E.card=r ∧ Clean O r F.past E) →
    ∀ p : ℝ, 0≤p → p≤1 → rate (q-r) n (q-r).factorial (r+a+ψ)≤p →
    Bernoulli.prob (F.domain q S) p
      (fun H => ¬ ∃ Y⊆H,Batch F O q r lam γ (residual F initial) marked S Y) ≤
      C*Real.exp (-(a+j+ψ/4)*Real.log n)

private theorem lower_step_density {q r j lam : ℕ} (jr : j<r) (rq : r<q)
    (inductionInput : Robust.OrdinaryInput (q-j) (r-j) lam) {a ψ : ℝ} (ha : 0<a) (hψ : 0<ψ) :
    ∃ γ₀ C : ℝ, 0<γ₀ ∧ 0<C ∧ ∀ γ : ℝ, 0<γ → γ≤γ₀ → ∀ᶠ n : ℕ in atTop,
      RankStep q r j lam a ψ γ C n := by
  obtain ⟨ζ,hζ,N,step⟩ := physical_lower_rank jr rq inductionInput ha hψ
  let K := max (2*extensionCoeff q r) ((2:ℝ)^(q-r)*exclusionCoeff q r)
  have ep : 0<extensionCoeff q r := by dsimp [extensionCoeff]; positivity
  have fp : 0<exclusionCoeff q r := by dsimp [exclusionCoeff]; positivity
  have kp : 0<K := lt_of_lt_of_le (by positivity : 0<2*extensionCoeff q r) (le_max_left ..)
  refine ⟨min 1 (ζ/K),Real.exp ((a+j+ψ/4)*Real.log 2),lt_min (by norm_num) (div_pos hζ kp),Real.exp_pos _,?_⟩
  intro γ hg small
  have unit := small.trans (min_le_left ..)
  have kγ := (le_div_iff₀ kp).mp (small.trans (min_le_right ..))
  have eγ := (mul_le_mul_of_nonneg_left (le_max_left (2*extensionCoeff q r) _) hg.le).trans kγ
  have fγ := (mul_le_mul_of_nonneg_left (le_max_right _ ((2:ℝ)^(q-r)*exclusionCoeff q r)) hg.le).trans kγ
  obtain ⟨M,hM⟩ := exists_nat_ge ((lam:ℝ)/γ)
  filter_upwards [eventually_ge_atTop (max M (max N (2*r+1)))] with n large
  intro F O initial marked S st sz good _ pos p hp hp' rateBound
  have room : (lam:ℝ)≤γ*n := by
    rw [mul_comm,←div_le_iff₀ hg]
    exact hM.trans (by exact_mod_cast (by omega : M≤n))
  have half : (n:ℝ)≤2*(n-S.card:ℕ) := by exact_mod_cast (by omega : n≤2*(n-S.card))
  have localExt : extensionCoeff q r*γ*n≤ζ*(n-S.card:ℕ) := calc
    _ ≤ extensionCoeff q r*γ*(2*(n-S.card:ℕ)) := mul_le_mul_of_nonneg_left half (by positivity)
    _ = (γ*(2*extensionCoeff q r))*(n-S.card:ℕ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right eγ (by positivity)
  have localForb : exclusionCoeff q r*γ*(n:ℝ)^(q-r)≤ζ*(n-S.card:ℕ)^(q-r) := calc
    _ ≤ exclusionCoeff q r*γ*(2*(n-S.card:ℕ))^(q-r) := by gcongr
    _ = (γ*((2:ℝ)^(q-r)*exclusionCoeff q r))*(n-S.card:ℕ)^(q-r) := by rw [mul_pow];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right fγ (by positivity)
  have pr := step n (by omega) O initial F γ S sz st hg unit room localExt localForb good pos p hp hp' rateBound
  rw [Bernoulli.prob_not]
  have includeEvents := Bernoulli.prob_mono_event (host:=F.domain q S) hp hp' (A:=fun H =>
      ∃ Y⊆H, (∀ t∈Y,t∈ordinary n q ∧ S⊆t ∧ F.usable O r lam γ (residual F initial) S t) ∧
        (∀ e∈ordinary n r,S⊆e → degree Y e=residual F initial e) ∧
        (∀ e∈ordinary n r,degree Y e≤residual F initial e))
    (B:=fun H => ∃ Y⊆H,Batch F O q r lam γ (residual F initial) marked S Y) (by
      intro H _ yes
      obtain ⟨Y,sub,valid,full,fit⟩ := yes
      refine ⟨Y,sub,⟨valid,fit,?_⟩⟩
      intro e he inside
      have ne : S≠e := by intro eq; have er := mem_ordinary.mp he; rw [eq] at sz; omega
      simp [ne,full e he inside])
  linarith only [pr,includeEvents]

/-- CONDITIONAL precover step, simultaneously for all ranks including r=1.
The thresholds γ₀ and C precede the density, order, host and the full
realized history. -/
theorem uniform_pivot_steps {q r lam : ℕ} (hr : 1≤r) (rq : r<q)
    (lower : ∀ j, 1≤j → j<r → Robust.OrdinaryInput (q-j) (r-j) lam)
    {a ψ : ℝ} (ha : 0<a) (hψ : 0<ψ) :
    ∃ γ₀ C : ℝ, 0<γ₀ ∧ 0<C ∧ ∀ γ : ℝ, 0<γ → γ≤γ₀ → ∀ᶠ n : ℕ in atTop,
      ∀ j, 1≤j → j≤r → RankStep q r j lam a ψ γ C n := by
  classical
  let ranks := Icc 1 r
  have per (j : ℕ) (hj : j∈ranks) :
      ∃ g C : ℝ,0<g ∧ 0<C ∧ ∀ γ, 0<γ → γ≤g → ∀ᶠ n : ℕ in atTop, RankStep q r j lam a ψ γ C n := by
    obtain ⟨lo,hi⟩ := mem_Icc.mp hj
    rcases lt_or_eq_of_le hi with less|rfl
    · exact lower_step_density less rq (lower j lo less) ha hψ
    · obtain ⟨g,C,hg,hC,ready⟩ := physical_terminal (lam:=lam) rq ha hψ
      refine ⟨g,C,hg,hC,?_⟩
      intro γ pos small
      filter_upwards [ready γ pos small] with n step
      intro F O initial marked S st sz good markedPos _ p hp hp' rateBound
      exact step F O initial marked S st sz good markedPos p hp hp' rateBound
  choose g c bound using fun j : ranks => per j.val j.property
  letI : Nonempty ranks := ⟨⟨r,mem_Icc.mpr ⟨hr,le_rfl⟩⟩⟩
  let g₀ := univ.inf' (univ_nonempty : (univ : Finset ranks).Nonempty) g
  let C := univ.sup' (univ_nonempty : (univ : Finset ranks).Nonempty) c
  have cpos := (bound (⟨r,mem_Icc.mpr ⟨hr,le_rfl⟩⟩ : ranks)).2.1
  refine ⟨g₀,C,(lt_inf'_iff _).mpr (fun j _ => (bound j).1),cpos.trans_le (le_sup' c (mem_univ _)),?_⟩
  intro γ hg small
  have allRanks : ∀ᶠ n : ℕ in atTop, ∀ j∈(univ : Finset ranks), RankStep q r j.val lam a ψ γ (c j) n :=
    (eventually_all_finset _).mpr (fun j hj => (bound j).2.2 γ hg (small.trans (inf'_le g hj)))
  filter_upwards [allRanks] with n ready
  intro j lo hi F O initial marked S st sz clean mpos supp p hp hp' rateBound
  let t : ranks := ⟨j,mem_Icc.mpr ⟨lo,hi⟩⟩
  exact (ready t (mem_univ _) F O initial marked S st sz clean mpos supp p hp hp' rateBound).trans
    (mul_le_mul_of_nonneg_right (le_sup' c (mem_univ t)) (Real.exp_pos _).le)

end DesignThresholds.Precover
