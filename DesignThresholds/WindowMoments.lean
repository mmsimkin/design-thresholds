module

public import DesignThresholds.LowerTail
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

/-! Finite Bonferroni bounds and the zero-count conclusion of the
factorial-moment method. The sample space may vary with the order. -/
noncomputable section
namespace DesignThresholds.Process
open Finset Bernoulli Filter
open scoped Classical Topology
variable {E I : Type*} [DecidableEq E] [DecidableEq I]

def jointMoment (Q : Finset E) (F : Finset I) (p : ℝ) (bad : Finset E→I→Prop) (k : ℕ) : ℝ :=
  ∑ G∈F.powersetCard k,prob Q p (fun H=>∀i∈G,bad H i)

omit [DecidableEq I] in
theorem jointMoment_eq (Q : Finset E) (F : Finset I) (p : ℝ) (bad : Finset E→I→Prop) (k : ℕ) :
    jointMoment Q F p bad k = expect Q p (fun H=>((F.filter (bad H)).card.choose k:ℝ)) := by
  unfold jointMoment
  calc _ = expect Q p (fun H=>∑G∈F.powersetCard k,if ∀i∈G,bad H i then (1:ℝ) else 0) := by
         rw [Bernoulli.expect_sum];simp_rw [expect_indicator]
       _ = _ := by
         unfold Bernoulli.expect;apply sum_congr rfl;intro H _
         congr 1
         have filter : (F.powersetCard k).filter (fun G=>∀i∈G,bad H i)=(F.filter (bad H)).powersetCard k := by
           ext G;simp only [mem_filter,mem_powersetCard,subset_iff]
           constructor
           · rintro ⟨⟨a,b⟩,c⟩;exact ⟨fun i hi=>⟨a hi,c i hi⟩,b⟩
           · rintro ⟨a,b⟩;exact ⟨⟨fun i hi=>(a hi).1,b⟩,fun i hi=>(a hi).2⟩
         simp [filter]

private theorem alternating_choose (v k : ℕ) :
    ∑j∈range (k+1),(-1:ℝ)^j*((v+1).choose j:ℝ)=(-1:ℝ)^k*(v.choose k:ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih,Nat.choose_succ_succ,Nat.cast_add,pow_succ]
    ring

private theorem truncated (n k : ℕ) :
    (∑j∈range (2*k+2),(-1:ℝ)^j*(n.choose j:ℝ)) ≤ (if n=0 then (1:ℝ) else 0) ∧
    (if n=0 then (1:ℝ) else 0) ≤ ∑j∈range (2*k+1),(-1:ℝ)^j*(n.choose j:ℝ) := by
  cases n with
  | zero =>
    have terms (j : ℕ) : (-1:ℝ)^j*(Nat.choose 0 j:ℝ) = if j=0 then 1 else 0 := by
      cases j <;> simp
    simp [terms]
  | succ n =>
    rw [alternating_choose n (2*k+1),alternating_choose n (2*k)]
    simp [pow_succ,pow_mul]

omit [DecidableEq I] in
theorem bonferroni_zero (Q : Finset E) (F : Finset I) {p : ℝ} (pn : 0≤p) (p1 : p≤1)
    (bad : Finset E→I→Prop) (k : ℕ) :
    ∑j∈range (2*k+2),(-1:ℝ)^j*jointMoment Q F p bad j ≤ prob Q p (fun H=>∀i∈F,¬bad H i) ∧
    prob Q p (fun H=>∀i∈F,¬bad H i) ≤ ∑j∈range (2*k+1),(-1:ℝ)^j*jointMoment Q F p bad j := by
  let cnt (H : Finset E) := (F.filter (bad H)).card
  have moment j : jointMoment Q F p bad j = expect Q p (fun H=>(Nat.choose (cnt H) j:ℝ)) := jointMoment_eq ..
  have eq (H : Finset E) : (∀i∈F,¬bad H i) ↔ cnt H=0 := by simp [cnt,filter_eq_empty_iff]
  rw [prob_congr p (fun H _=>eq H),←expect_indicator]
  simp_rw [moment,←Bernoulli.expect_const_mul,←Bernoulli.expect_sum]
  exact ⟨expect_mono Q pn p1 (fun H _=>(truncated (cnt H) k).1),
    expect_mono Q pn p1 (fun H _=>(truncated (cnt H) k).2)⟩

private theorem poisson_squeeze (P : ℕ→ℝ) (M : ℕ→ℕ→ℝ) (μ w : ℝ)
    (bracket : ∀k : ℕ,∀ᶠ n : ℕ in atTop,
      (∑j∈range (2*k+2),(-1:ℝ)^j*M n j)≤P n ∧ P n≤∑j∈range (2*k+1),(-1:ℝ)^j*M n j)
    (mom : ∀j,Tendsto (fun n=>M n j) atTop (𝓝 (w*(μ^j/j.factorial)))) :
    Tendsto P atTop (𝓝 (w*Real.exp (-μ))) := by
  let terms (j : ℕ) := w*((-μ)^j/j.factorial)
  have series : Tendsto (fun k : ℕ=>∑j∈range k,terms j) atTop (𝓝 (w*Real.exp (-μ))) := by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div]
    simpa only [terms,mul_sum] using ((Real.summable_pow_div_factorial (-μ)).hasSum.tendsto_sum_nat.const_mul w)
  have approx (k : ℕ) : Tendsto (fun n=>∑j∈range k,(-1:ℝ)^j*M n j) atTop (𝓝 (∑j∈range k,terms j)) := by
    apply tendsto_finsetSum
    intro j _
    convert (mom j).const_mul ((-1:ℝ)^j) using 2
    dsimp [terms];rw [neg_pow];ring
  rw [Metric.tendsto_atTop]
  intro ε ep
  obtain ⟨k,hk⟩ := Metric.tendsto_atTop.mp series (ε/2) (by positivity)
  have evlo := (approx (2*k+2)).eventually_const_lt (sub_lt_self _ (show 0<ε/2 by positivity))
  have evhi := (approx (2*k+1)).eventually_lt_const (lt_add_of_pos_right _ (show 0<ε/2 by positivity))
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((bracket k).and (evlo.and evhi))
  refine ⟨N,fun n hn=>?_⟩
  obtain ⟨⟨a,b⟩,c,d⟩ := hN n hn
  have h₁ := hk (2*k+2) (by omega)
  have h₂ := hk (2*k+1) (by omega)
  simp only [Real.dist_eq,abs_lt] at h₁ h₂ ⊢
  exact ⟨by linarith only [a,c,h₁.1],by linarith only [b,d,h₂.2]⟩

/-- From all binomial moments, recover the probability of no defects.
The input inequalities may begin at different orders for each truncation. -/
theorem poisson_zero (P : ℕ→ℝ) (M : ℕ→ℕ→ℝ) (μ : ℝ)
    (bracket : ∀k : ℕ,∀ᶠ n : ℕ in atTop,
      (∑j∈range (2*k+2),(-1:ℝ)^j*M n j)≤P n ∧ P n≤∑j∈range (2*k+1),(-1:ℝ)^j*M n j)
    (mom : ∀j,Tendsto (fun n=>M n j) atTop (𝓝 (μ^j/j.factorial))) :
    Tendsto P atTop (𝓝 (Real.exp (-μ))) := by
  simpa only [one_mul] using poisson_squeeze P M μ 1 bracket (fun j=>by simpa only [one_mul] using mom j)

private theorem counted_truncation (n t k : ℕ) :
    (∑ j∈range (2*k+2),(-1:ℝ)^j*((j+t).choose t:ℝ)*(n.choose (j+t):ℝ)) ≤
        (if n=t then (1:ℝ) else 0) ∧
      (if n=t then (1:ℝ) else 0) ≤ ∑ j∈range (2*k+1),(-1:ℝ)^j*((j+t).choose t:ℝ)*(n.choose (j+t):ℝ) := by
  have factor (j : ℕ) : ((j+t).choose t:ℝ)*(n.choose (j+t):ℝ) = (n.choose t:ℝ)*((n-t).choose j:ℝ) := by
    exact_mod_cast (by simpa [mul_comm] using (Nat.choose_mul (n:=n) (k:=j+t) (s:=t) (by omega)) :
      (j+t).choose t*n.choose (j+t)=n.choose t*(n-t).choose j)
  have terms (k : ℕ) :
      ∑ j∈range k,(-1:ℝ)^j*((j+t).choose t:ℝ)*(n.choose (j+t):ℝ) =
        (n.choose t:ℝ)*∑ j∈range k,(-1:ℝ)^j*((n-t).choose j:ℝ) := by
    rw [mul_sum]
    apply sum_congr rfl;intro j _
    rw [mul_assoc,factor];ring
  have mid : (if n=t then (1:ℝ) else 0)=(n.choose t:ℝ)*(if n-t=0 then 1 else 0) := by
    rcases lt_trichotomy n t with lt|eq|gt
    · simp [Nat.choose_eq_zero_of_lt lt,lt.ne]
    · simp [eq]
    · simp [gt.ne',show n-t≠0 by omega]
  rw [terms,terms,mid]
  exact ⟨mul_le_mul_of_nonneg_left (truncated (n-t) k).1 (Nat.cast_nonneg _),
    mul_le_mul_of_nonneg_left (truncated (n-t) k).2 (Nat.cast_nonneg _)⟩

omit [DecidableEq I] in
theorem bonferroni_count (Q : Finset E) (F : Finset I) {p : ℝ} (pn : 0≤p) (p1 : p≤1)
    (bad : Finset E→I→Prop) (t k : ℕ) :
    let P := prob Q p (fun H=>(F.filter (bad H)).card=t)
    let M (j : ℕ) := ((j+t).choose t:ℝ)*jointMoment Q F p bad (j+t)
    (∑j∈range (2*k+2),(-1:ℝ)^j*M j)≤P ∧ P≤∑j∈range (2*k+1),(-1:ℝ)^j*M j := by
  dsimp only
  rw [←expect_indicator]
  simp_rw [jointMoment_eq,←Bernoulli.expect_const_mul,←Bernoulli.expect_sum,←mul_assoc]
  exact ⟨expect_mono Q pn p1 (fun H _=>(counted_truncation _ t k).1),
    expect_mono Q pn p1 (fun H _=>(counted_truncation _ t k).2)⟩

/-- Binomial moments give each fixed point mass. The sample spaces and the
family of defects may vary with the order. -/
theorem poisson_count {E I : ℕ→Type} [∀n,DecidableEq (E n)]
    (Q : (n : ℕ)→Finset (E n)) (F : (n : ℕ)→Finset (I n)) (p : ℕ→ℝ)
    (bad : (n : ℕ)→Finset (E n)→I n→Prop) (μ : ℝ)
    (valid : ∀ᶠ n : ℕ in atTop,0≤p n ∧ p n≤1)
    (mom : ∀j,Tendsto (fun n=>jointMoment (Q n) (F n) (p n) (bad n) j) atTop (𝓝 (μ^j/j.factorial)))
    (t : ℕ) :
    Tendsto (fun n=>prob (Q n) (p n) (fun H=>((F n).filter (bad n H)).card=t)) atTop
      (𝓝 (μ^t/t.factorial*Real.exp (-μ))) := by
  apply poisson_squeeze _ (fun n j=>((j+t).choose t:ℝ)*jointMoment (Q n) (F n) (p n) (bad n) (j+t)) μ (μ^t/t.factorial)
  · intro k
    exact valid.mono (fun n h=>bonferroni_count (Q n) (F n) h.1 h.2 (bad n) t k)
  · intro j
    convert (mom (j+t)).const_mul ((j+t).choose t:ℝ) using 2
    have fac : ((j+t).choose t:ℝ)*j.factorial*t.factorial=(j+t).factorial := by
      exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial j t
    rw [pow_add]
    field_simp
    linear_combination -(μ^j*μ^t)*fac

end DesignThresholds.Process
