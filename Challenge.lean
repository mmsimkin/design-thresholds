module

public import Mathlib

/-!
# Hitting times and sharp thresholds for partite and ordinary designs

Fix natural numbers q > r ≥ 1 and lam ≥ 1. The blocks have size q and the
faces size r. In the partite model, n is the size of each of q labelled
parts and we require every transversal face of every type. In the ordinary
model, n is the total number of vertices.

For q = 3, r = 2 and lam = 1, the three parts can represent rows, columns
and symbols. A block permits a symbol in a cell. Covering every pair once
fills every cell and uses each symbol once per row and column, giving a
Latin square. The first prefix covering all 3n² pairs supports such a square
with high probability. At p = (2 log n + x)/n the probability of a square
tends to exp(−3 exp(−x)). These are specializations with no prescribed entries.

Dong Yeap Kang, Jaehoon Kim, Hyunwoo Lee and Abhishek Methuku first proved
the ordinary hitting-time, sharp threshold and critical-window results.
-/

@[expose] public section
noncomputable section

namespace DesignThresholds

/-- All transversal k-sets, each meeting k distinct parts. -/
def partite (q n k : ℕ) : Finset (Finset (Fin q × Fin n)) :=
  ((Finset.univ : Finset (Fin q × Fin n)).powersetCard k).filter
    (fun t => (t.image Prod.fst).card = k)

/-- All ordinary k-sets on the n labelled vertices. -/
def ordinary (n k : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ : Finset (Fin n)).powersetCard k

/-- Ordinary divisibility conditions at every level from 0 through r − 1.
Admissible orders are unbounded, since they include n = q + t q! for all natural t. -/
def Admissible (q r lam n : ℕ) : Prop :=
  ∀ i : ℕ, i < r → (q - i).choose (r - i) ∣ lam * (n - i).choose (r - i)

section
variable {V : Type*} [DecidableEq V]

/-- Number of blocks of H containing the face e. -/
def degree (H : Finset (Finset V)) (e : Finset V) : ℕ :=
  (H.filter fun t => e ⊆ t).card

/-- Some subset of the available blocks covers each face in F exactly lam
times. Blocks are distinct even for lam greater than one. -/
def Solvable (F : Finset (Finset V)) (lam : ℕ) (H : Finset (Finset V)) : Prop :=
  ∃ Y ⊆ H, ∀ e ∈ F, degree Y e = lam

namespace Process

/-- The first k blocks of an ordering, using zero-based ranks. -/
def initial (Q : Finset (Finset V)) (order : ↥Q ≃ Fin Q.card) (k : ℕ) :
    Finset (Finset V) :=
  (Q.attach.filter (fun t => (order t).val < k)).image Subtype.val

/-- At every prefix, minimum face degree at least lam suffices for a design.
The converse is deterministic. For large n the full host reaches that degree,
so by monotonicity this is equivalent to equality of the two first times. -/
def Good (Q F : Finset (Finset V)) (lam : ℕ) (order : ↥Q ≃ Fin Q.card) : Prop :=
  ∀ k ≤ Q.card, (∀ e ∈ F, lam ≤ degree (initial Q order k) e) →
    Solvable F lam (initial Q order k)

/-- Probability of a good order among all bijective assignments of ranks. -/
def fraction (Q F : Finset (Finset V)) (lam : ℕ) : ℝ := by
  classical
  let orders : Finset (↥Q ≃ Fin Q.card) := Finset.univ
  exact ((orders.filter (Good Q F lam)).card : ℝ) / (orders.card : ℝ)

/-- Center for the expected face degree in the additive window, with k = lam − 1. -/
def windowMean (r k : ℕ) (x : ℝ) (n : ℕ) :=
  r * Real.log n + k * Real.log (Real.log n) + x

/-- Sampling probability in the window. For each fixed real x and the parameters
below this belongs to [0,1] for all sufficiently large n. -/
def windowRate (s r k : ℕ) (c x : ℝ) (n : ℕ) :=
  c * windowMean r k x n / (n : ℝ) ^ s

end Process
end

namespace Bernoulli

variable {E : Type*} [DecidableEq E]

/-- Probability of sampling exactly H ⊆ Q when each element is kept
independently with probability p. -/
def weight (Q H : Finset E) (p : ℝ) : ℝ :=
  p ^ H.card * (1 - p) ^ (Q \ H).card

/-- Sum over the labelled subsets of Q satisfying the event, counting each
host once. This polynomial gives the event probability for p in [0,1]. -/
def prob (Q : Finset E) (p : ℝ) (event : Finset E → Prop) : ℝ := by
  classical
  exact ∑ H ∈ Q.powerset.filter event, weight Q H p

end Bernoulli

/-- Probability that the independent sample contains a transversal design. -/
def partiteProb (q r lam n : ℕ) (p : ℝ) : ℝ :=
  Bernoulli.prob (partite q n q) p (Solvable (partite q n r) lam)

/-- Probability that the independent sample contains an ordinary design. -/
def ordinaryProb (q r lam n : ℕ) (p : ℝ) : ℝ :=
  Bernoulli.prob (ordinary n q) p (Solvable (ordinary n r) lam)

/-- Logarithmic scale with s = q − r and c = 1 for partite or s! for ordinary. -/
def rate (s n : ℕ) (c x : ℝ) : ℝ :=
  c * x * Real.log (n : ℝ) / (n : ℝ) ^ s

/-- Uniformly in p, success has probability at most err below the lower
bound and at least 1 − err above the upper bound, including both endpoints. -/
def SharpAt (s r n : ℕ) (c psi err : ℝ) (success : ℝ → ℝ) : Prop :=
  ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
    (p ≤ rate s n c ((r : ℝ) - psi) → success p ≤ err) ∧
    (rate s n c ((r : ℝ) + psi) ≤ p → 1 - err ≤ success p)

/-- Two-sided sharp threshold as the size of each part tends to infinity. -/
def PartiteSharp (q r lam : ℕ) : Prop :=
  ∀ psi : ℝ, 0 < psi → psi < (r : ℝ) →
  ∀ err : ℝ, 0 < err →
  ∃ N : ℕ, ∀ n ≥ N,
    SharpAt (q - r) r n 1 psi err (partiteProb q r lam n)

/-- Two-sided sharp threshold along all admissible ordinary orders. -/
def OrdinarySharp (q r lam : ℕ) : Prop :=
  ∀ psi : ℝ, 0 < psi → psi < (r : ℝ) →
  ∀ err : ℝ, 0 < err →
  ∃ N : ℕ, ∀ n ≥ N, Admissible q r lam n →
    SharpAt (q - r) r n ((q - r).factorial : ℝ) psi err (ordinaryProb q r lam n)

/-- Infimum of sampling probabilities attaining success level u. The level
theorems assert that this infimum is eventually attained. -/
def levelThreshold (success : ℝ → ℝ) (u : ℝ) : ℝ :=
  sInf {p | p ∈ Set.Icc (0 : ℝ) 1 ∧ success p = u}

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
  sorry

/-- Independent sampling has sharp thresholds with leading constants
r (q − r)! in the ordinary model and r in the partite model. -/
theorem main_theorem :
    ∀ q r lam : ℕ, 1 ≤ r → r < q → 1 ≤ lam →
      OrdinarySharp q r lam ∧ PartiteSharp q r lam :=
  sorry

/-- The least p attaining any fixed partite success level u in (0,1)
is asymptotic to r log n / n^(q − r). -/
theorem partite_threshold_level {q r lam : ℕ} (hr : 1 ≤ r) (rq : r < q) (hl : 1 ≤ lam)
    {u : ℝ} (up : 0 < u) (u1 : u < 1) :
    let p (n : ℕ) := levelThreshold (partiteProb q r lam n) u
    (∀ᶠ n : ℕ in atTop, IsLeast {t | t ∈ Set.Icc (0 : ℝ) 1 ∧ partiteProb q r lam n t = u} (p n)) ∧
      Tendsto (fun n => p n / rate (q - r) n 1 r) atTop (𝓝 1) :=
  sorry

/-- The corresponding ordinary threshold along admissible orders
has the additional factor (q − r)!. -/
theorem ordinary_threshold_level {q r lam : ℕ} (hr : 1 ≤ r) (rq : r < q) (hl : 1 ≤ lam)
    {u : ℝ} (up : 0 < u) (u1 : u < 1) :
    let l := atTop ⊓ 𝓟 {n | Admissible q r lam n}
    let p (n : ℕ) := levelThreshold (ordinaryProb q r lam n) u
    (∀ᶠ n in l, IsLeast {t | t ∈ Set.Icc (0 : ℝ) 1 ∧ ordinaryProb q r lam n t = u} (p n)) ∧
      Tendsto (fun n => p n / rate (q - r) n (q - r).factorial r) l (𝓝 1) :=
  sorry

/-- At each fixed offset x the partite design probability tends to
the zero-count probability for the Poisson law below. -/
theorem partite_sharp_window {q r lam : ℕ} (hr : 1 ≤ r) (rq : r < q) (hl : 1 ≤ lam) (x : ℝ) :
    Tendsto (fun n => partiteProb q r lam n (windowRate (q - r) r (lam - 1) 1 x n))
      atTop (𝓝 (Real.exp (-((q.choose r : ℝ) *
        ((r : ℝ) ^ (lam - 1) / (lam - 1).factorial) * Real.exp (-x))))) :=
  sorry

/-- The ordinary design probability has the analogous limit along
admissible orders, with coefficient 1/r! in the Poisson mean. -/
theorem ordinary_sharp_window {q r lam : ℕ} (hr : 1 ≤ r) (rq : r < q) (hl : 1 ≤ lam) (x : ℝ) :
    Tendsto (fun n => ordinaryProb q r lam n
      (windowRate (q - r) r (lam - 1) (q - r).factorial x n))
      (atTop ⊓ 𝓟 {n | Admissible q r lam n})
      (𝓝 (Real.exp (-(1 / (r.factorial : ℝ) *
        ((r : ℝ) ^ (lam - 1) / (lam - 1).factorial) * Real.exp (-x))))) :=
  sorry

/-- For every fixed t, the probability of exactly t transversal faces of
degree below lam converges to the Poisson mass at t. -/
theorem partite_deficient_count {q r lam : ℕ} (hr : 1 ≤ r) (rq : r < q) (hl : 1 ≤ lam)
    (x : ℝ) (t : ℕ) :
    let μ := (q.choose r : ℝ) * (Real.exp (-x) * (r : ℝ) ^ (lam - 1) / (lam - 1).factorial)
    Tendsto (fun n => Bernoulli.prob (partite q n q) (windowRate (q - r) r (lam - 1) 1 x n)
      (fun H => ((partite q n r).filter (fun e => degree H e < lam)).card = t))
      atTop (𝓝 (μ ^ t / t.factorial * Real.exp (-μ))) :=
  sorry

/-- The ordinary deficient-face count also has a Poisson limit, along
all orders including inadmissible ones. -/
theorem ordinary_deficient_count {q r lam : ℕ} (hr : 1 ≤ r) (rq : r < q) (hl : 1 ≤ lam)
    (x : ℝ) (t : ℕ) :
    let μ := (1 / (r.factorial : ℝ)) * (Real.exp (-x) * (r : ℝ) ^ (lam - 1) / (lam - 1).factorial)
    Tendsto (fun n => Bernoulli.prob (ordinary n q)
      (windowRate (q - r) r (lam - 1) (q - r).factorial x n)
      (fun H => ((ordinary n r).filter (fun e => degree H e < lam)).card = t))
      atTop (𝓝 (μ ^ t / t.factorial * Real.exp (-μ))) :=
  sorry

end Registered
end DesignThresholds
end
