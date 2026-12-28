module

public import DesignThresholds

/-! The eight statements in Challenge, proved by the project's public theorems.
The proof graph imports the original definitions independently of Challenge. -/

public section
noncomputable section
namespace DesignThresholds
namespace Registered
open Filter Process
open scoped Topology

/-- In both settings the fraction of good orders tends to one. Only the
ordinary conclusion requires admissibility. -/
theorem hitting_theorem :
    ∀ q r lam : ℕ, 1 ≤ r → r < q → 1 ≤ lam →
    ∀ err : ℝ, 0 < err → ∃ N : ℕ, ∀ n ≥ N,
      (Admissible q r lam n →
        1 - err ≤ fraction (ordinary n q) (ordinary n r) lam) ∧
      1 - err ≤ fraction (partite q n q) (partite q n r) lam :=
  Process.hitting_theorem

/-- Independent sampling has sharp thresholds with leading constants
r (q − r)! in the ordinary model and r in the partite model. -/
theorem main_theorem :
    ∀ q r lam : ℕ, 1 ≤ r → r < q → 1 ≤ lam →
      OrdinarySharp q r lam ∧ PartiteSharp q r lam :=
  DesignThresholds.main_theorem

/-- The least p attaining any fixed partite success level u in (0,1)
is asymptotic to r log n / n^(q − r). -/
theorem partite_threshold_level {q r lam : ℕ} (hr : 1 ≤ r) (rq : r < q) (hl : 1 ≤ lam)
    {u : ℝ} (up : 0 < u) (u1 : u < 1) :
    let p (n : ℕ) := levelThreshold (partiteProb q r lam n) u
    (∀ᶠ n : ℕ in atTop, IsLeast {t | t ∈ Set.Icc (0 : ℝ) 1 ∧ partiteProb q r lam n t = u} (p n)) ∧
      Tendsto (fun n => p n / rate (q - r) n 1 r) atTop (𝓝 1) :=
  DesignThresholds.partite_threshold_level hr rq hl up u1

/-- The corresponding ordinary threshold along admissible orders
has the additional factor (q − r)!. -/
theorem ordinary_threshold_level {q r lam : ℕ} (hr : 1 ≤ r) (rq : r < q) (hl : 1 ≤ lam)
    {u : ℝ} (up : 0 < u) (u1 : u < 1) :
    let l := atTop ⊓ 𝓟 {n | Admissible q r lam n}
    let p (n : ℕ) := levelThreshold (ordinaryProb q r lam n) u
    (∀ᶠ n in l, IsLeast {t | t ∈ Set.Icc (0 : ℝ) 1 ∧ ordinaryProb q r lam n t = u} (p n)) ∧
      Tendsto (fun n => p n / rate (q - r) n (q - r).factorial r) l (𝓝 1) :=
  DesignThresholds.ordinary_threshold_level hr rq hl up u1

/-- At each fixed offset x the partite design probability tends to
the zero-count probability for the Poisson law below. -/
theorem partite_sharp_window {q r lam : ℕ} (hr : 1 ≤ r) (rq : r < q) (hl : 1 ≤ lam) (x : ℝ) :
    Tendsto (fun n => partiteProb q r lam n (windowRate (q - r) r (lam - 1) 1 x n))
      atTop (𝓝 (Real.exp (-((q.choose r : ℝ) *
        ((r : ℝ) ^ (lam - 1) / (lam - 1).factorial) * Real.exp (-x))))) :=
  Process.partite_sharp_window hr rq hl x

/-- The ordinary design probability has the analogous limit along
admissible orders, with coefficient 1/r! in the Poisson mean. -/
theorem ordinary_sharp_window {q r lam : ℕ} (hr : 1 ≤ r) (rq : r < q) (hl : 1 ≤ lam) (x : ℝ) :
    Tendsto (fun n => ordinaryProb q r lam n
      (windowRate (q - r) r (lam - 1) (q - r).factorial x n))
      (atTop ⊓ 𝓟 {n | Admissible q r lam n})
      (𝓝 (Real.exp (-(1 / (r.factorial : ℝ) *
        ((r : ℝ) ^ (lam - 1) / (lam - 1).factorial) * Real.exp (-x))))) :=
  Process.ordinary_sharp_window hr rq hl x

/-- For every fixed t, the probability of exactly t transversal faces of
degree below lam converges to the Poisson mass at t. -/
theorem partite_deficient_count {q r lam : ℕ} (hr : 1 ≤ r) (rq : r < q) (hl : 1 ≤ lam)
    (x : ℝ) (t : ℕ) :
    let μ := (q.choose r : ℝ) * (Real.exp (-x) * (r : ℝ) ^ (lam - 1) / (lam - 1).factorial)
    Tendsto (fun n => Bernoulli.prob (partite q n q) (windowRate (q - r) r (lam - 1) 1 x n)
      (fun H => ((partite q n r).filter (fun e => degree H e < lam)).card = t))
      atTop (𝓝 (μ ^ t / t.factorial * Real.exp (-μ))) :=
  Process.partite_deficient_count hr rq hl x t

/-- The ordinary deficient-face count also has a Poisson limit, along
all orders including inadmissible ones. -/
theorem ordinary_deficient_count {q r lam : ℕ} (hr : 1 ≤ r) (rq : r < q) (hl : 1 ≤ lam)
    (x : ℝ) (t : ℕ) :
    let μ := (1 / (r.factorial : ℝ)) * (Real.exp (-x) * (r : ℝ) ^ (lam - 1) / (lam - 1).factorial)
    Tendsto (fun n => Bernoulli.prob (ordinary n q)
      (windowRate (q - r) r (lam - 1) (q - r).factorial x n)
      (fun H => ((ordinary n r).filter (fun e => degree H e < lam)).card = t))
      atTop (𝓝 (μ ^ t / t.factorial * Real.exp (-μ))) :=
  Process.ordinary_deficient_count hr rq hl x t

end Registered
end DesignThresholds
end
