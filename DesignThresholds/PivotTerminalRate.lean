module

public import DesignThresholds.PivotStage
public import DesignThresholds.TerminalPivot

@[expose] public section

/-! The ordinary terminal star retains its sharp factorial coefficient after
all physical precover exclusions. -/
noncomputable section
open scoped Classical
open Filter Topology
namespace DesignThresholds.Precover
open Finset

theorem ordinary_star_eventually (r s : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ S∈ordinary n r,
      (1/(s.factorial:ℝ)-ε)*(n:ℝ)^s ≤ (degree (ordinary n (r+s)) S:ℝ) := by
  let q := r+s
  have limit : Tendsto (fun n : ℕ => (1-(q:ℝ)/(n:ℝ))^s) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:= (1:ℝ)) |>.sub (tendsto_const_div_atTop_nhds_zero_nat (q:ℝ))).pow s
  have hf : 0<(s.factorial:ℝ) := by positivity
  have gap : 1-ε*s.factorial<1 := by nlinarith [mul_pos hε hf]
  filter_upwards [limit.eventually_const_lt gap,eventually_ge_atTop (q+1)] with n close large
  intro S hS
  have hn : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have hq : q≤n := by omega
  have hc : (n-q:ℕ)≤n-r+1-s := by dsimp [q] at *; omega
  have lb := Nat.pow_le_choose (α:=ℝ) s (n-r)
  have left : (((n-q:ℕ):ℝ)^s)/(s.factorial:ℝ) ≤ ((n-r).choose s:ℝ) := by
    apply le_trans _ lb
    gcongr
  have ratio : (n:ℝ)^s*(1-(q:ℝ)/(n:ℝ))^s=((n-q:ℕ):ℝ)^s := by
    rw [←mul_pow,Nat.cast_sub hq]
    congr 1
    field_simp
  change _ ≤ ((star (ordinary n (r+s)) S).card:ℝ)
  rw [card_ordinary_star S (by rw [mem_ordinary.mp hS]; omega),mem_ordinary.mp hS,Nat.add_sub_cancel_left]
  apply le_trans _ left
  rw [le_div_iff₀ hf,←ratio]
  have b := mul_le_mul_of_nonneg_left close.le (pow_nonneg hn.le s)
  convert b using 1
  field_simp

namespace Restrictions
variable {n : ℕ} (F : Restrictions n)

/-- Permitted physical terminal choices, with the full assigned pool visible. -/
def terminalPool (O : Set (Finset (Fin n))) (q r lam : ℕ) (γ : ℝ)
    (m : Finset (Fin n)→ℕ) (S : Finset (Fin n)) :=
  (F.domain q S).filter (F.usable O r lam γ m S)

theorem terminalPool_eq {q r lam : ℕ} (O : Set (Finset (Fin n))) (γ : ℝ)
    (m : Finset (Fin n)→ℕ) (S : Finset (Fin n)) (er : S.card=r) (pos : m S≠0) :
    F.terminalPool O q r lam γ m S =
      star (ordinary n q) S \ star (F.forbidden O q r lam γ m S) S := by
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
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨base,fun P hP part => ok (Or.inr (Or.inr (Or.inl ⟨P,hP,part⟩)))⟩,ok⟩

end Restrictions

/-- At the threshold rate, every positive terminal pivot gets at least
(r+a+ψ/2)log n expected permitted trials. The density is selected before
n, the pivot and all history data. -/
theorem terminal_mean {q r lam : ℕ} (rq : r<q) {a ψ : ℝ} (ha : 0<a) (hψ : 0<ψ) :
    ∃ γ₀ : ℝ, 0<γ₀ ∧ ∀ γ : ℝ, 0<γ → γ≤γ₀ → ∀ᶠ n : ℕ in atTop,
      ∀ (F : Restrictions n) (O : Set (Finset (Fin n))) (initial : Finset (Fin n)→ℕ)
        (S : Finset (Fin n)), Stage q r lam γ O initial F → S.card=r → Clean O r F.past S →
      residual F initial S≠0 → ∀ p : ℝ, rate (q-r) n (q-r).factorial (r+a+ψ)≤p →
        (r+a+ψ/2)*Real.log n ≤ p*(F.terminalPool O q r lam γ (residual F initial) S).card := by
  let s := q-r
  let total := (r:ℝ)+a+ψ
  let ε := ψ/(4*(s.factorial:ℝ)*total)
  have ht : 0<total := by dsimp [total]; positivity
  have hs : 0<(s.factorial:ℝ) := by positivity
  have he : 0<ε := by dsimp [ε]; positivity
  have hk : 0<exclusionCoeff q r := by dsimp [exclusionCoeff]; positivity
  refine ⟨min 1 (ε/exclusionCoeff q r),lt_min (by norm_num) (div_pos he hk),?_⟩
  intro γ hg small
  have loss := (le_div_iff₀ hk).mp (small.trans (min_le_right ..))
  obtain ⟨N,hN⟩ := exists_nat_ge ((lam:ℝ)/γ)
  filter_upwards [ordinary_star_eventually r s he,eventually_ge_atTop (max N 1)] with n starBound large
  intro F O initial S st er clean pos p rateBound
  have hn : 1≤n := by omega
  have num : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have room : (lam:ℝ)≤γ*n := by
    rw [mul_comm,←div_le_iff₀ hg]
    exact hN.trans (by exact_mod_cast (by omega : N≤n))
  have cap := st.exclusion_bound rq hg (small.trans (min_le_left ..)) hn room er (Subset.rfl) clean
  let A := F.terminalPool O q r lam γ (residual F initial) S
  have spent : (degree (ordinary n q) S:ℝ)≤ A.card+degree (F.forbidden O q r lam γ (residual F initial) S) S := by
    dsimp only [A]
    rw [F.terminalPool_eq O γ _ S er pos]
    exact_mod_cast card_le_card_sdiff_add_card (s:=star (ordinary n q) S) (t:=star (F.forbidden O q r lam γ (residual F initial) S) S)
  have raw := starBound S (mem_ordinary.mpr er)
  rw [show r+s=q by dsimp [s];omega] at raw
  have lost : (degree (F.forbidden O q r lam γ (residual F initial) S) S:ℝ) ≤ ε*(n:ℝ)^s :=
    cap.trans (mul_le_mul_of_nonneg_right (by linarith only [loss] : exclusionCoeff q r*γ≤ε) (by positivity))
  have count : (1/(s.factorial:ℝ)-2*ε)*(n:ℝ)^s ≤ (A.card:ℝ) := by linarith only [raw,spent,lost]
  have logPos : 0≤Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have ratePos : 0≤rate s n s.factorial total := by unfold rate; positivity
  have lower := mul_le_mul_of_nonneg_left count ratePos
  have eq : rate s n s.factorial total*((1/(s.factorial:ℝ)-2*ε)*(n:ℝ)^s)=
      ((r:ℝ)+a+ψ/2)*Real.log n := by
    dsimp only [rate,ε]
    field_simp
    dsimp only [total]
    ring
  exact eq ▸ (lower.trans (mul_le_mul_of_nonneg_right rateBound (Nat.cast_nonneg _)))

end DesignThresholds.Precover

namespace DesignThresholds.Precover
open Finset

/-- The data carried by one actual successful batch. -/
structure Batch {n : ℕ} (F : Restrictions n) (O : Set (Finset (Fin n))) (q r lam : ℕ)
    (γ : ℝ) (m : Finset (Fin n)→ℕ) (marked : Finset (Finset (Fin n))) (S : Finset (Fin n))
    (Y : Finset (Finset (Fin n))) : Prop where
  allowed : ∀ Q∈Y,Q∈ordinary n q ∧ S⊆Q ∧ F.usable O r lam γ m S Q
  fit : ∀ e∈ordinary n r,degree Y e≤m e
  through : ∀ e∈ordinary n r,S⊆e → m e-degree Y e=if S=e ∧ S∈marked then 1 else 0

/-- Failure of a rank-r batch at the original physical rate, including
unmarked zero-demand and marked positive-demand terminal pivots. -/
theorem physical_terminal {q r lam : ℕ} (rq : r<q) {a ψ : ℝ} (ha : 0<a) (hψ : 0<ψ) :
    ∃ γ₀ C : ℝ, 0<γ₀ ∧ 0<C ∧ ∀ γ : ℝ, 0<γ → γ≤γ₀ → ∀ᶠ n : ℕ in atTop,
      ∀ (F : Restrictions n) (O : Set (Finset (Fin n))) (initial : Finset (Fin n)→ℕ)
        (marked : Finset (Finset (Fin n))) (S : Finset (Fin n)), Stage q r lam γ O initial F →
      S.card=r → Clean O r F.past S → (S∈marked → 0<residual F initial S) →
      ∀ p : ℝ, 0≤p → p≤1 → rate (q-r) n (q-r).factorial (r+a+ψ)≤p →
      Bernoulli.prob (F.domain q S) p
        (fun H => ¬ ∃ Y⊆H,Batch F O q r lam γ (residual F initial) marked S Y) ≤
        C*Real.exp (-(a+r+ψ/4)*Real.log n) := by
  have β : 0<a+r+ψ/4 := by positivity
  obtain ⟨C,hC,tail⟩ := terminal_pivot (α:=r+a+ψ/2) β (by linarith) lam
  obtain ⟨γ₀,hγ₀,mean⟩ := terminal_mean (lam:=lam) rq ha hψ
  refine ⟨γ₀,C,hγ₀,hC,?_⟩
  intro γ hg small
  filter_upwards [mean γ hg small,eventually_ge_atTop 1] with n count hn
  intro F O initial marked S st er clean markedPos p hp hp' rateBound
  let m := residual F initial
  let A := F.terminalPool O q r lam γ m S
  have spec (t) (ht : t∈A) : t.card=q ∧ S⊆t ∧ F.usable O r lam γ m S t :=
    ⟨mem_ordinary.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp ht).1).1).1,
      (mem_filter.mp (mem_filter.mp (mem_filter.mp ht).1).1).2,(mem_filter.mp ht).2⟩
  by_cases zero : m S=0
  · have no : S∉marked := fun h => (markedPos h).ne' zero
    have yes (H : Finset (Finset (Fin n))) : ∃ Y⊆H,Batch F O q r lam γ m marked S Y := by
      refine ⟨∅,empty_subset _,⟨by simp,by simp [degree],?_⟩⟩
      intro e he se
      obtain rfl := eq_of_subset_of_card_le se ((mem_ordinary.mp he).trans er.symm).le
      simp [degree,no,zero]
    apply le_trans _ (mul_nonneg hC.le (Real.exp_pos _).le)
    simp [Bernoulli.prob,yes,m] at *
  · have bad := tail S n q r hn er m (S∈marked) ((Nat.sub_le ..).trans (st.host.bounded S))
      markedPos (F.domain q S) A (filter_subset ..) (fun t ht => ⟨(spec t ht).1,(spec t ht).2.1⟩)
      (fun t ht f sub sz side => (F.usable_side (spec t ht).2.2 sub sz side).1) p hp hp'
      (count F O initial S st er clean zero p rateBound)
    apply le_trans _ bad
    apply Bernoulli.prob_mono_event hp hp'
    intro H _ failed found
    obtain ⟨Y,sub,allowed,fit,_,remaining⟩ := found
    apply failed ⟨Y,sub.trans inter_subset_left,⟨?_,?_,?_⟩⟩
    · intro Q hQ
      have inA := (mem_inter.mp (sub hQ)).2
      exact ⟨mem_ordinary.mpr (allowed Q hQ).1,(spec Q inA).2⟩
    · exact fun e he => fit e (mem_ordinary.mp he)
    · intro e he part
      obtain rfl := eq_of_subset_of_card_le part ((mem_ordinary.mp he).trans er.symm).le
      simpa only [true_and] using remaining

end DesignThresholds.Precover
