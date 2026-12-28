module

public import DesignThresholds.PivotSample
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! The change of size and failure exponent for an ordinary pivot link. -/
noncomputable section
open Filter Topology
namespace DesignThresholds.Precover

theorem link_rate (s j : ℕ) {c a b : ℝ} (hc : 0≤c) (ha : 0≤a) (hab : a<b) :
    ∀ᶠ n : ℕ in atTop, rate s (n-j) c a ≤ rate s n c b := by
  have limit : Tendsto (fun n : ℕ => (n:ℝ)/((n-j:ℕ):ℝ)) atTop (𝓝 1) := by
    apply (tendsto_natCast_div_add_atTop (-(j:ℝ))).congr'
    filter_upwards [eventually_ge_atTop j] with n hn
    simp [Nat.cast_sub hn,sub_eq_add_neg]
  have lim : Tendsto (fun n : ℕ => a*((n:ℝ)/((n-j:ℕ):ℝ))^s) atTop (𝓝 a) := by
    simpa using (limit.pow s).const_mul a
  filter_upwards [eventually_ge_atTop (j+1),lim.eventually_lt_const hab] with n large ratio
  have pos : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have den : 0 < ((n-j:ℕ):ℝ) := by exact_mod_cast (by omega : 0<n-j)
  have logmono : Real.log ((n-j:ℕ):ℝ) ≤ Real.log (n:ℝ) :=
    Real.log_le_log den (by exact_mod_cast Nat.sub_le n j)
  have logpos : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1≤n))
  unfold rate
  calc
    _ ≤ c*a*Real.log n / ((n-j:ℕ):ℝ)^s := by gcongr
    _ = c*Real.log n*(a*((n:ℝ)/((n-j:ℕ):ℝ))^s)/(n:ℝ)^s := by
      rw [div_pow]
      field_simp
    _ ≤ c*b*Real.log n/(n:ℝ)^s := by
      rw [mul_right_comm c b]
      gcongr

/-- The lower-rank error at n'=n-j is bounded by a fixed multiple of the
same power of n, uniformly over all pivots and previous histories. -/
theorem link_error (d : ℝ) (hd : 0≤d) {j n : ℕ} (large : 2*j+1 ≤ n) :
    Real.exp (-d*Real.log ((n-j:ℕ):ℝ)) ≤ Real.exp (d*Real.log 2)*Real.exp (-d*Real.log n) := by
  have h : 0<((n-j:ℕ):ℝ) := by exact_mod_cast (by omega : 0 < n-j)
  have h' : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have small : (n:ℝ) ≤ 2*((n-j:ℕ):ℝ) := by exact_mod_cast (by omega : n≤ 2*(n-j))
  have mono := Real.log_le_log h' small
  rw [Real.log_mul (by norm_num) h.ne'] at mono
  rw [←Real.exp_add,Real.exp_le_exp]
  nlinarith [mul_nonneg hd (sub_nonneg.mpr mono)]

/-- CONDITIONAL ordinary lower-rank pivot step. The tolerance and minimum
order are chosen before the pivot, history, link complex and assigned domain.
The conclusion is a probability statement on the actual assigned physical
blocks. The link-instance bounds must be verified for the current history. -/
theorem lower_rank_pivot {q r j lam : ℕ} (jr : j<r) (rq : r<q)
    (inductionInput : Robust.OrdinaryInput (q-j) (r-j) lam)
    {a ψ : ℝ} (ha : 0<a) (hψ : 0<ψ) :
    ∃ ζ : ℝ, 0<ζ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ (S : Finset (Fin n)) (_size : S.card=j)
      (O : Set (Finset (Fin (n-S.card)))) (m : Finset (Fin n) → ℕ)
      (B Z : Finset (Finset (Fin (n-S.card)))),
      Robust.OrdinaryDivisible q r n m → (∀ e, m e≤lam) →
      Robust.Instance (ordinary (n-S.card)) {Finset.univ} (q-j) (r-j) lam (n-S.card) ζ O
        (fun e => m (lift S e)) Z →
      B ⊆ ordinary (n-S.card) (q-j) →
      (∀ t∈ordinary (n-S.card) (q-j), t ∉ B →
        t∈Z ∨ ∃ e∈ordinary (n-S.card) (r-j), e⊆t ∧ m (lift S e)=0) →
      (∀ Q∈B \ Z, ∀ f ⊆ lift S Q, f.card = r → ¬ S ⊆ f → m f = lam) →
      ∀ p : ℝ, rate (q-r) n (q-r).factorial (r+a+ψ) ≤ p → p ≤ 1 →
      1-Real.exp ((a+j+ψ/4)*Real.log 2)*Real.exp (-(a+j+ψ/4)*Real.log n) ≤
        Bernoulli.prob (B.map (liftEmbedding S)) p (fun H =>
          ∃ Y ⊆ H \ Z.map (liftEmbedding S), Y ⊆ ordinary n q ∧
            (∀ e ∈ ordinary n r, S ⊆ e → degree Y e = m e) ∧
            (∀ e ∈ ordinary n r, degree Y e ≤ m e)) := by
  have ar : 0 < a+j+ψ/4 := by positivity
  obtain ⟨ζ,pos,N,solve⟩ := inductionInput (a+j+ψ/4) (ψ/4) ar (by positivity)
  have gap : (r:ℝ)+a+ψ/2 < r+a+ψ := by linarith
  obtain ⟨N₁,compare⟩ := eventually_atTop.mp (link_rate (q-r) j (c := ((q-r).factorial:ℝ))
    (by positivity) (by positivity) gap)
  refine ⟨ζ,pos,max N₁ (max (N+j) (2*j+1)),?_⟩
  intro n large S size O m B Z div bounded inst dom assigned side p rateBound hp
  subst j
  have diff : q-S.card-(r-S.card)=q-r := by omega
  have args : ((r-S.card:ℕ):ℝ)+(a+S.card+ψ/4)+ψ/4 = r+a+ψ/2 := by
    rw [Nat.cast_sub jr.le]; ring
  have ind := solve (n-S.card) (by omega) O _ Z inst (divisible_link S jr.le div)
  rw [diff,args] at ind
  have logPos : 0 ≤ Real.log ((n-S.card:ℕ):ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1≤n-S.card))
  have ratePos : 0≤rate (q-r) (n-S.card) (q-r).factorial (r+a+ψ/2) := by unfold rate; positivity
  have transfer := physical_step S jr.le rq.le m bounded B Z dom assigned side ratePos
    ((compare n (by omega)).trans rateBound) hp
  have err := link_error (a+S.card+ψ/4) ar.le (j := S.card) (n := n) (by omega)
  exact (sub_le_sub_left err 1).trans (ind.trans transfer)

end DesignThresholds.Precover
