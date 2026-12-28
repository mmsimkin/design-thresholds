module

public import DesignThresholds.DependentTheorem
public import DesignThresholds.HittingWrappers
public import DesignThresholds.WindowTransfer

@[expose] public section

/-! The original uniform-order hitting-time theorem and the solution
probabilities in its additive window. -/
noncomputable section
namespace DesignThresholds.Process
open Filter
open scoped Topology

theorem hitting_theorem : HittingTarget :=
  Arrival.hitting_of_dependent (fun _ _ _ hr rq hl=>Dependent.ordinary_input hr rq hl)
    (fun _ _ _ hr rq hl=>Dependent.partite_input hr rq hl)

/-- The additive window on admissible ordinary orders. -/
theorem ordinary_sharp_window {q r lam : ℕ} (hr : 1≤r) (rq : r<q) (hl : 1≤lam) (x : ℝ) :
    Tendsto (fun n=>ordinaryProb q r lam n (windowRate (q-r) r (lam-1) (q-r).factorial x n))
      (atTop ⊓ 𝓟 {n | Admissible q r lam n})
      (𝓝 (Real.exp (-(1/(r.factorial:ℝ)*(r^(lam-1)/(lam-1).factorial)*Real.exp (-x))))) :=
  ordinary_solution_window hitting_theorem hr rq hl x

/-- The additive window when n is the size of each part. -/
theorem partite_sharp_window {q r lam : ℕ} (hr : 1≤r) (rq : r<q) (hl : 1≤lam) (x : ℝ) :
    Tendsto (fun n=>partiteProb q r lam n (windowRate (q-r) r (lam-1) 1 x n))
      atTop (𝓝 (Real.exp (-((q.choose r:ℝ)*(r^(lam-1)/(lam-1).factorial)*Real.exp (-x))))) :=
  partite_solution_window hitting_theorem hr rq hl x

end DesignThresholds.Process
