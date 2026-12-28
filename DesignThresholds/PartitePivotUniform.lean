module

public import DesignThresholds.PartiteTerminal

@[expose] public section

/-! A single density and success bound work for all partite pivot ranks,
under the stated lower-rank induction hypothesis only. -/
noncomputable section
open Filter Topology
namespace DesignThresholds.Precover.Partite
open Finset Cascade

/-- The per-rank estimate on the fixed assigned domain. -/
def RankStep (q r j lam : ℕ) (a ψ γ C : ℝ) (n : ℕ) : Prop :=
  ∀ (F : Restrictions q n) (O : Set (Row q n)) (initial : Row q n→ℕ)
    (marked : Finset (Row q n)) (S : Row q n), Stage q r lam γ O initial F →
    S∈partite q n j → Survives (F.records r O) S → (S∈marked → 0<residual F initial S) →
    (∀ E, S⊆E → residual F initial E≠0 → E∈partite q n r ∧ Survives (F.records r O) E) →
    ∀ p : ℝ, 0≤p → p≤1 → rate (q-r) n 1 (r+a+ψ)≤p →
    Bernoulli.prob (F.domain S) p
      (fun H => ¬ ∃ Y⊆H,Batch F O r lam γ (residual F initial) marked S Y) ≤
      C*Real.exp (-(a+j+ψ/4)*Real.log n)

private theorem lower_step_density {q r j lam : ℕ} (jr : j<r) (rq : r<q)
    (inductionInput : Robust.PartiteInput (q-j) (r-j) lam) {a ψ : ℝ} (ha : 0<a) (hψ : 0<ψ) :
    ∃ γ₀ C : ℝ, 0<γ₀ ∧ 0<C ∧ ∀ γ : ℝ, 0<γ → γ≤γ₀ → ∀ᶠ n : ℕ in atTop,
      RankStep q r j lam a ψ γ C n := by
  obtain ⟨ζ,hζ,N,step⟩ := physical_lower_rank jr rq inductionInput ha hψ
  let K := max (extensionCoeff q r) (Restrictions.exclusionCoeff q r)
  have ep : 0<extensionCoeff q r := by dsimp [extensionCoeff];positivity
  have kp : 0<K := ep.trans_le (le_max_left ..)
  refine ⟨min 1 (ζ/K),1,lt_min zero_lt_one (div_pos hζ kp),zero_lt_one,?_⟩
  intro γ hg small
  have unit := small.trans (min_le_left ..)
  have kγ := (le_div_iff₀ kp).mp (small.trans (min_le_right ..))
  have eγ : extensionCoeff q r*γ≤K*γ := (mul_le_mul_of_nonneg_right (le_max_left (extensionCoeff q r) _) hg.le)
  have fγ : Restrictions.exclusionCoeff q r*γ≤K*γ := (mul_le_mul_of_nonneg_right (le_max_right _ (Restrictions.exclusionCoeff q r)) hg.le)
  obtain ⟨M,hM⟩ := exists_nat_ge ((lam:ℝ)/γ)
  filter_upwards [eventually_ge_atTop (max M N)] with n hn
  intro F O initial marked S st legal good _ pos p hp hp' rateBound
  let pivot : Pivot q n j := ⟨S,legal⟩
  have room : (lam:ℝ)≤γ*n := by rw [mul_comm,←div_le_iff₀ hg];exact hM.trans (by exact_mod_cast (by omega : M≤n))
  have pr := step n (by omega) O initial F γ pivot st hg unit room (eγ.trans ((mul_comm K γ).le.trans kγ))
    (fγ.trans ((mul_comm K γ).le.trans kγ)) good pos p hp hp' rateBound
  dsimp only [pivot] at pr
  rw [Bernoulli.prob_not,one_mul]
  have includeEvents := Bernoulli.prob_mono_event (host:=F.domain S) hp hp' (A:=fun H =>
      ∃ Y⊆H, (∀ t∈Y,t∈partite q n q ∧ S⊆t ∧ F.usable O r lam γ (residual F initial) S t) ∧
        (∀ e∈partite q n r,S⊆e → degree Y e=residual F initial e) ∧
        (∀ e∈partite q n r,degree Y e≤residual F initial e))
    (B:=fun H => ∃ Y⊆H,Batch F O r lam γ (residual F initial) marked S Y) (by
      intro H _ yes
      obtain ⟨Y,sub,valid,full,fit⟩ := yes
      refine ⟨Y,sub,⟨valid,fit,?_⟩⟩
      intro e he inside
      have ne : S≠e := by intro eq; have er := (mem_partite.mp he).1; have sz := (mem_partite.mp legal).1;rw [eq] at sz; omega
      simp [ne,full e he inside])
  unfold Restrictions.usable at includeEvents
  linarith only [pr,includeEvents]

/-- CONDITIONAL precover step, simultaneously for all ranks including r=1.
The thresholds γ₀ and C precede the density, order, host and the full
realized history. -/
theorem uniform_pivot_steps {q r lam : ℕ} (hr : 1≤r) (rq : r<q)
    (lower : ∀ j, 1≤j → j<r → Robust.PartiteInput (q-j) (r-j) lam)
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
    · obtain ⟨g,C,hg,hC,ready⟩ := physical_terminal (lam:=lam) hr rq ha hψ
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

end DesignThresholds.Precover.Partite
