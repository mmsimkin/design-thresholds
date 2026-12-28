module

public import DesignThresholds.WindowMoments
public import DesignThresholds.WindowNormalizers
public import DesignThresholds.WindowBinomial
public import DesignThresholds.WindowJoint

@[expose] public section

/-! Binomial moments and the Poisson zero probability in the window for regular
physical stars with codegree at most n^(s-1). -/
noncomputable section
namespace DesignThresholds.Process
open Finset Bernoulli Filter
open scoped Classical Topology

theorem window_joint_moment {E I : ℕ→Type} [∀n,DecidableEq (E n)] [∀n,DecidableEq (I n)]
    {r s : ℕ} (hr : 1≤r) (hs : 1≤s) (k : ℕ) (c x a A : ℝ) (cp : 0<c) (ap : 0<a)
    (Q : (n : ℕ)→Finset (E n)) (F : (n : ℕ)→Finset (I n)) (S : (n : ℕ)→I n→Finset (E n)) (D : ℕ→ℕ)
    (full : ∀n,∀i∈F n,S n i⊆Q n) (size : ∀n,∀i∈F n,(S n i).card=D n)
    (co : ∀n,∀i∈F n,∀j∈F n,i≠j → (S n i∩S n j).card≤n^(s-1))
    (count : Tendsto (fun n : ℕ=>((F n).card:ℝ)/(n:ℝ)^r) atTop (𝓝 a))
    (lower : ∀ᶠ n : ℕ in atTop,(n:ℝ)^s-A*(n:ℝ)^(s-1)≤c*D n)
    (upper : ∀ᶠ n : ℕ in atTop,c*D n≤(n:ℝ)^s) (j : ℕ) :
    Tendsto (fun n=>jointMoment (Q n) (F n) (windowRate s r k c x n) (fun H i=>(H∩S n i).card<k+1) j)
      atTop (𝓝 ((a*(Real.exp (-x)*r^k/k.factorial))^j/j.factorial)) := by
  let p := windowRate s r k c x
  let μ := a*(Real.exp (-x)*r^k/k.factorial)
  let bad (n : ℕ) (H : Finset (E n)) (i : I n) := (H∩S n i).card<k+1
  have hscale := window_scale hr hs k c x A cp D lower upper
  have valid := hscale.nonnegative.and (hscale.rate_zero.eventually_le_const zero_lt_one)
  have bottom := hscale.binomial_small
  let D' (n : ℕ) := D n-(j-1)*n^(s-1)
  let missed (n : ℕ) := (1-p n)^(j*((j-1)*n^(s-1)))
  have smaller := window_scale hr hs k c x (A+c*(j-1:ℕ)) cp D' (trimmed_count cp.le lower (j-1))
    (upper.mono fun n h=> (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le ..)) cp.le).trans h)
  have rare : Tendsto missed atTop (𝓝 1) := by
    simpa only [missed,p,Nat.mul_assoc] using shared_avoidance (r:=r) hs k (j*(j-1)) c x cp valid
  have scale := choose_normalizer (fun n=>(F n).card) hr ap count j
  have finish {U : ℕ→ℕ} (hU : Tendsto (fun n : ℕ=>(n:ℝ)^r*binomialSmall (U n) (k+1) (p n))
      atTop (𝓝 (Real.exp (-x)*r^k/k.factorial))) :
      Tendsto (fun n=>((F n).card.choose j:ℝ)*binomialSmall (U n) (k+1) (p n)^j)
      atTop (𝓝 (μ^j/j.factorial)) := by
    have h := scale.mul (hU.pow j)
    have target : a^j/(j.factorial:ℝ)*(Real.exp (-x)*(r:ℝ)^k/k.factorial)^j=μ^j/j.factorial := by
      dsimp [μ];rw [mul_pow];ring
    rw [target] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    rw [mul_pow];field_simp [np.ne']
  have down := rare.mul (finish bottom)
  simp only [one_mul] at down
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' down (finish smaller.binomial_small)
  all_goals filter_upwards [valid] with n pv
  · have inner (G) (hg : G∈(F n).powersetCard j) :
        missed n * binomialSmall (D n) (k+1) (p n)^j ≤ prob (Q n) (p n) (fun H=>∀i∈G,bad n H i) := by
      obtain ⟨sub,card⟩ := mem_powersetCard.mp hg
      simpa only [card,missed] using (joint_star_bounds (Q n) G (S n) (k+1) (D n) (n^(s-1))
        (fun i hi=>full n i (sub hi)) (fun i hi=>size n i (sub hi)) (fun i hi e he=>co n i (sub hi) e (sub he)) pv.1 pv.2).1
    apply le_trans _ (sum_le_sum inner)
    simp [mul_left_comm]
  · have inner (G) (hg : G∈(F n).powersetCard j) :
        prob (Q n) (p n) (fun H=>∀i∈G,bad n H i) ≤ binomialSmall (D' n) (k+1) (p n)^j := by
      obtain ⟨sub,card⟩ := mem_powersetCard.mp hg
      simpa only [card,D'] using (joint_star_bounds (Q n) G (S n) (k+1) (D n) (n^(s-1))
        (fun i hi=>full n i (sub hi)) (fun i hi=>size n i (sub hi)) (fun i hi e he=>co n i (sub hi) e (sub he)) pv.1 pv.2).2
    exact (sum_le_sum inner).trans_eq (by simp)

theorem window_probability {E I : ℕ→Type} [∀n,DecidableEq (E n)] [∀n,DecidableEq (I n)]
    {r s : ℕ} (hr : 1≤r) (hs : 1≤s) (k : ℕ) (c x a A : ℝ) (cp : 0<c) (ap : 0<a)
    (Q : (n : ℕ)→Finset (E n)) (F : (n : ℕ)→Finset (I n)) (S : (n : ℕ)→I n→Finset (E n)) (D : ℕ→ℕ)
    (full : ∀n,∀i∈F n,S n i⊆Q n) (size : ∀n,∀i∈F n,(S n i).card=D n)
    (co : ∀n,∀i∈F n,∀j∈F n,i≠j → (S n i∩S n j).card≤n^(s-1))
    (count : Tendsto (fun n : ℕ=>((F n).card:ℝ)/(n:ℝ)^r) atTop (𝓝 a))
    (lower : ∀ᶠ n : ℕ in atTop,(n:ℝ)^s-A*(n:ℝ)^(s-1)≤c*D n)
    (upper : ∀ᶠ n : ℕ in atTop,c*D n≤(n:ℝ)^s) :
    Tendsto (fun n=>prob (Q n) (windowRate s r k c x n) (fun H=>∀i∈F n,k+1≤(H∩S n i).card))
      atTop (𝓝 (Real.exp (-(a*(Real.exp (-x)*r^k/k.factorial))))) := by
  let p := windowRate s r k c x
  let μ := a*(Real.exp (-x)*r^k/k.factorial)
  let bad (n : ℕ) (H : Finset (E n)) (i : I n) := (H∩S n i).card<k+1
  let m (n j : ℕ) := jointMoment (Q n) (F n) (p n) (bad n) j
  have hscale := window_scale hr hs k c x A cp D lower upper
  have valid := hscale.nonnegative.and (hscale.rate_zero.eventually_le_const zero_lt_one)
  apply poisson_zero _ m μ
  · intro j
    filter_upwards [valid] with n pair
    simpa only [m,bad,not_lt] using bonferroni_zero (Q n) (F n) pair.1 pair.2 (bad n) j
  exact window_joint_moment hr hs k c x a A cp ap Q F S D full size co count lower upper

end DesignThresholds.Process
