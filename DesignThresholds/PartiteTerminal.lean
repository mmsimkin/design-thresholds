module

public import DesignThresholds.PartitePivotStage

@[expose] public section

/-! The terminal pivot has exactly n^(q−r) prospective physical blocks.
It retains one copy at marked roots, including when the initial demand is one. -/
noncomputable section
open scoped Classical
open Filter Topology
namespace DesignThresholds.Precover.Partite
open Finset Cascade
namespace Restrictions
variable {q n : ℕ} (F : Restrictions q n)

def usable (O : Set (Row q n)) (r lam : ℕ) (γ : ℝ) (m : Row q n→ℕ) (S Q : Row q n) :=
  ¬F.rejects r lam γ O m S Q

/-- Permitted physical terminal choices, with the full assigned pool visible. -/
def terminalPool (O : Set (Row q n)) (r lam : ℕ) (γ : ℝ)
    (m : Row q n→ℕ) (S : Row q n) :=
  (F.domain S).filter (F.usable O r lam γ m S)

theorem terminalPool_eq {r lam : ℕ} (O : Set (Row q n)) (γ : ℝ)
    (m : Row q n→ℕ) (S : Row q n) (er : S.card=r) (pos : m S≠0) :
    F.terminalPool O r lam γ m S =
      star (partite q n q) S \ star (F.forbidden r lam γ O m S) S := by
  ext Q
  constructor
  · intro h
    obtain ⟨pool,ok⟩ := mem_filter.mp h
    exact mem_sdiff.mpr ⟨(mem_filter.mp pool).1,fun forbid => ok (mem_filter.mp (mem_filter.mp forbid).1).2.2⟩
  · intro h
    obtain ⟨base,out⟩ := mem_sdiff.mp h
    have positive : ∀ e∈Q.powersetCard r, S⊆e → m e≠0 := by
      intro e he sub
      have eq := eq_of_subset_of_card_le sub ((mem_powersetCard.mp he).2.trans er.symm).le
      rwa [←eq]
    have ok : F.usable O r lam γ m S Q := fun no =>
      out (mem_filter.mpr ⟨mem_filter.mpr ⟨base,positive,no⟩,(mem_filter.mp base).2⟩)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨base,fun P hP part => ok (Or.inr (Or.inr (Or.inl (fun ok=>ok P (mem_union_right _ hP) part))))⟩,ok⟩

end Restrictions

/-- At the threshold rate, every positive terminal pivot gets at least
(r+a+ψ/2)log n expected permitted trials. The density is selected before
n, the pivot and all history data. -/
theorem terminal_mean {q r lam : ℕ} (hr : 1≤r) (rq : r<q) {a ψ : ℝ} (ha : 0<a) (hψ : 0<ψ) :
    ∃ γ₀ : ℝ, 0<γ₀ ∧ ∀ γ : ℝ, 0<γ → γ≤γ₀ → ∀ᶠ n : ℕ in atTop,
      ∀ (F : Restrictions q n) (O : Set (Row q n)) (initial : Row q n→ℕ)
        (S : Row q n), Stage q r lam γ O initial F → S∈partite q n r → Survives (F.records r O) S →
      residual F initial S≠0 → ∀ p : ℝ, rate (q-r) n 1 (r+a+ψ)≤p →
        (r+a+ψ/2)*Real.log n ≤ p*(F.terminalPool O r lam γ (residual F initial) S).card := by
  let s := q-r
  let total := (r:ℝ)+a+ψ
  let ε := ψ/(2*total)
  have ht : 0<total := by dsimp [total]; positivity
  have he : 0<ε := by dsimp [ε]; positivity
  have hk : 0<Restrictions.exclusionCoeff q r := by dsimp [Restrictions.exclusionCoeff]; positivity
  refine ⟨min 1 (ε/Restrictions.exclusionCoeff q r),lt_min (by norm_num) (div_pos he hk),?_⟩
  intro γ hg small
  have loss := (le_div_iff₀ hk).mp (small.trans (min_le_right ..))
  obtain ⟨N,hN⟩ := exists_nat_ge ((lam:ℝ)/γ)
  filter_upwards [eventually_ge_atTop (max N 1)] with n large
  intro F O initial S st er clean pos p rateBound
  have hn : 1≤n := by omega
  have num : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have room : (lam:ℝ)≤γ*n := by
    rw [mul_comm,←div_le_iff₀ hg]
    exact hN.trans (by exact_mod_cast (by omega : N≤n))
  have cap := F.exclusion hr rq hg (small.trans (min_le_left ..)) hn room st.host st.blocks st.fit st.pastRank st.specialRank
    st.pastDegree st.specialDegree st.budget er Subset.rfl clean
  let A := F.terminalPool O r lam γ (residual F initial) S
  have spent : (degree (partite q n q) S:ℝ)≤ A.card+degree (F.forbidden r lam γ O (residual F initial) S) S := by
    dsimp only [A]
    rw [F.terminalPool_eq O γ _ S (mem_partite.mp er).1 pos]
    exact_mod_cast card_le_card_sdiff_add_card (s:=star (partite q n q) S) (t:=star (F.forbidden r lam γ O (residual F initial) S) S)
  have raw : (degree (partite q n q) S:ℝ)=(n:ℝ)^s := by exact_mod_cast card_partite_face_star er
  have lost : (degree (F.forbidden r lam γ O (residual F initial) S) S:ℝ) ≤ ε*(n:ℝ)^s :=
    cap.trans (mul_le_mul_of_nonneg_right (by linarith only [loss] : Restrictions.exclusionCoeff q r*γ≤ε) (by positivity))
  have count : (1-ε)*(n:ℝ)^s ≤ (A.card:ℝ) := by linarith only [raw,spent,lost]
  have logPos : 0≤Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have ratePos : 0≤rate s n 1 total := by unfold rate; positivity
  have lower := mul_le_mul_of_nonneg_left count ratePos
  have eq : rate s n 1 total*((1-ε)*(n:ℝ)^s)=
      ((r:ℝ)+a+ψ/2)*Real.log n := by
    dsimp only [rate,ε]
    field_simp
    dsimp only [total]
    ring
  exact eq ▸ (lower.trans (mul_le_mul_of_nonneg_right rateBound (Nat.cast_nonneg _)))

end DesignThresholds.Precover.Partite

namespace DesignThresholds.Precover.Partite
open Finset Cascade

/-- The data carried by one actual successful batch. -/
structure Batch {q n : ℕ} (F : Restrictions q n) (O : Set (Row q n)) (r lam : ℕ)
    (γ : ℝ) (m : Row q n→ℕ) (marked : Finset (Row q n)) (S : Row q n)
    (Y : Finset (Row q n)) : Prop where
  allowed : ∀ Q∈Y,Q∈partite q n q ∧ S⊆Q ∧ F.usable O r lam γ m S Q
  fit : ∀ e∈partite q n r,degree Y e≤m e
  through : ∀ e∈partite q n r,S⊆e → m e-degree Y e=if S=e ∧ S∈marked then 1 else 0

/-- Failure of a rank-r batch at the original physical rate, including
unmarked zero-demand and marked positive-demand terminal pivots. -/
theorem physical_terminal {q r lam : ℕ} (hr : 1≤r) (rq : r<q) {a ψ : ℝ} (ha : 0<a) (hψ : 0<ψ) :
    ∃ γ₀ C : ℝ, 0<γ₀ ∧ 0<C ∧ ∀ γ : ℝ, 0<γ → γ≤γ₀ → ∀ᶠ n : ℕ in atTop,
      ∀ (F : Restrictions q n) (O : Set (Row q n)) (initial : Row q n→ℕ)
        (marked : Finset (Row q n)) (S : Row q n), Stage q r lam γ O initial F →
      S∈partite q n r → Survives (F.records r O) S → (S∈marked → 0<residual F initial S) →
      ∀ p : ℝ, 0≤p → p≤1 → rate (q-r) n 1 (r+a+ψ)≤p →
      Bernoulli.prob (F.domain S) p
        (fun H => ¬ ∃ Y⊆H,Batch F O r lam γ (residual F initial) marked S Y) ≤
        C*Real.exp (-(a+r+ψ/4)*Real.log n) := by
  have β : 0<a+r+ψ/4 := by positivity
  obtain ⟨C,hC,tail⟩ := terminal_pivot (α:=r+a+ψ/2) β (by linarith) lam
  obtain ⟨γ₀,hγ₀,mean⟩ := terminal_mean (lam:=lam) hr rq ha hψ
  refine ⟨γ₀,C,hγ₀,hC,?_⟩
  intro γ hg small
  filter_upwards [mean γ hg small,eventually_ge_atTop 1] with n count hn
  intro F O initial marked S st rank clean markedPos p hp hp' rateBound
  have er := (mem_partite.mp rank).1
  let m := residual F initial
  let A := F.terminalPool O r lam γ m S
  have spec (t) (ht : t∈A) : t∈partite q n q ∧ S⊆t ∧ F.usable O r lam γ m S t :=
    ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp ht).1).1).1,
      (mem_filter.mp (mem_filter.mp (mem_filter.mp ht).1).1).2,(mem_filter.mp ht).2⟩
  by_cases zero : m S=0
  · have no : S∉marked := fun h => (markedPos h).ne' zero
    have yes (H : Finset (Row q n)) : ∃ Y⊆H,Batch F O r lam γ m marked S Y := by
      refine ⟨∅,empty_subset _,⟨by simp,by simp [degree],?_⟩⟩
      intro e he se
      obtain rfl := eq_of_subset_of_card_le se (((mem_partite.mp he).1).trans er.symm).le
      simp [degree,no,zero]
    apply le_trans _ (mul_nonneg hC.le (Real.exp_pos _).le)
    simp [Bernoulli.prob,yes,m] at *
  · have bad := tail S n q r hn er m (S∈marked) ((Nat.sub_le ..).trans (st.host.bounded S))
      markedPos (F.domain S) A (filter_subset ..) (fun t ht => ⟨(mem_partite.mp (spec t ht).1).1,(spec t ht).2.1⟩)
      (fun t ht f sub sz side => (F.usable_side (spec t ht).2.2 sub sz side).1) p hp hp'
      (count F O initial S st rank clean zero p rateBound)
    apply le_trans _ bad
    apply Bernoulli.prob_mono_event hp hp'
    intro H _ failed found
    obtain ⟨Y,sub,_,fit,_,remaining⟩ := found
    apply failed ⟨Y,sub.trans inter_subset_left,⟨?_,?_,?_⟩⟩
    · intro Q hQ
      have inA := (mem_inter.mp (sub hQ)).2
      exact spec Q inA
    · exact fun e he => fit e ((mem_partite.mp he).1)
    · intro e he part
      obtain rfl := eq_of_subset_of_card_le part (((mem_partite.mp he).1).trans er.symm).le
      simpa only [true_and] using remaining

end DesignThresholds.Precover.Partite
