module

public import DesignThresholds.CoreReady
public import DesignThresholds.FiniteHitting

@[expose] public section

/-! Appendix B's hitting statement, with exactly the dependent
decomposition theorem as input in each physical setting. -/
noncomputable section
namespace DesignThresholds.Process.Arrival
open Finset Filter Bulk.Product
open scoped Classical Topology

private theorem family_limit (V : ℕ→Type) [∀n,DecidableEq (V n)] [∀n,Fintype (V n)]
    (ambient : ∀n,ℕ→Finset (Finset (V n))) (classes : ∀n,Finset (Finset (V n)))
    (congruent : ∀n,(Finset (V n)→ℕ)→Prop) (q r lam d : ℕ) (hr : 1≤r) (rq : r<q) (lp : 1≤lam)
    (c A : ℝ) (cp : 0<c) (D : ℕ→ℕ) (admissible : ℕ→Prop)
    (dep : Dependent.Input V ambient classes congruent q r lam)
    (host : ∀n,StarHost (ambient n q) (ambient n r) r d (D n) (n^(q-r-1)))
    (shape : ∀n,∀f∈ambient n r,f.card=r)
    (full : ∀ᶠ n : ℕ in atTop, (n:ℝ)^(q-r)-A*(n:ℝ)^(q-r-1)≤c*D n)
    (ready : ∀n,admissible n → ∀L,∀ R : LowRepair (ambient n q) (ambient n r) L lam,
      ∀ ζ : ℝ,0≤ζ → ((L.card*lam*(q.choose r):ℕ):ℝ)≤ζ*n →
      Robust.Instance (ambient n) (classes n) q r lam n ζ (Robust.complete (ambient n) r) R.residual ∅ ∧
        congruent n R.residual)
    (initial : ∃ b : ℝ,0<b ∧ b<((r:ℝ)-1/32)/4 ∧ ∀err : ℝ,0<err → ∀ᶠ n : ℕ in atTop,∀P : Rates,
      P.core=rate (q-r) n c (r-1/32) → P.early=rate (q-r) n c (r-1/64) →
      P.late=rate (q-r) n c (r+1/32) →
      prob (P.law (ambient n q)) (abort (ambient n q) (ambient n r) r n lam b P)≤err) :
    ∀err : ℝ,0<err → ∀ᶠ n : ℕ in atTop,admissible n → 1-err≤fraction (ambient n q) (ambient n r) lam := by
  obtain ⟨b,bp,small,events⟩ := initial
  let K := (2:ℝ)^d*(c*((r:ℝ)-1/32))
  let τ := 1/(4*c)
  have rp : 1≤(r:ℝ) := Nat.one_le_cast.mpr hr
  have rr : 0<(r:ℝ)-1/32 := by linarith only [rp]
  obtain ⟨ζ,zp,C,Cp,service⟩ := dep 1 (b/2) K τ zero_lt_one (by positivity) (by dsimp [K];positivity)
    (by dsimp [τ];positivity)
  intro err errp
  have decay := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [full,service,core_budget (s:=q-r) hr (by omega) c A b cp bp small,
    LowRepair.sparse_eventually q r lam zp,half_threshold bp,events (err/2) (by positivity),
    choose_rates (s:=q-r) hr (by omega) cp Cp,decay.eventually_le_const (show 0<err/2 by positivity)] with n deg serve budget sparse half noAbort draw remainder
  intro eligible
  obtain ⟨P,core,aux,early,late⟩ := draw
  have fee := noAbort P core early late
  have finite := finite_hitting (ambient n q) (ambient n r) r n lam b P (shape n) lp ((n:ℝ)^(-(1:ℝ)))
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by
      intro L y successful R
      have h := core_ready (host n) (shape n) core (fun J tiny=>by
        rw [core]
        exact (budget (D n) J deg tiny).2.2) half successful R
      obtain ⟨instanceOK,balanced⟩ := ready n eligible L R ζ zp.le (sparse L.card successful.small)
      rw [aux]
      exact serve _ _ _ instanceOK balanced _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2)
  change (n:ℝ)^(-(1:ℝ))≤err/2 at remainder
  linarith only [fee,finite,remainder]

theorem ordinary_hitting_of_dependent {q r lam : ℕ} (hr : 1≤r) (rq : r<q) (lp : 1≤lam)
    (h : Dependent.OrdinaryInput q r lam) (err : ℝ) (ep : 0<err) :
    ∀ᶠ n : ℕ in atTop,Admissible q r lam n → 1-err≤fraction (ordinary n q) (ordinary n r) lam := by
  let s := q-r
  apply family_limit Fin ordinary (fun _=>{univ}) (Robust.OrdinaryDivisible q r) q r lam (q.choose r)
    hr rq lp s.factorial (((r+s:ℕ):ℝ)*s) (by positivity) (fun n=>(n-r).choose s)
    (Admissible q r lam) h (ordinary_star_host rq) (fun _ _ hf=>mem_ordinary.mp hf) _
    (fun _ a _ R ζ zn small=>R.ordinary_input hr lp a zn small) (ordinary_abort hr rq lp) err ep
  exact (eventually_ge_atTop (r+s)).mono fun n hn=>(binomial_star_accuracy hn).1

theorem partite_hitting_of_dependent {q r lam : ℕ} (hr : 1≤r) (rq : r<q) (lp : 1≤lam)
    (h : Dependent.PartiteInput q r lam) (err : ℝ) (ep : 0<err) :
    ∀ᶠ n : ℕ in atTop,1-err≤fraction (partite q n q) (partite q n r) lam := by
  have all := family_limit (fun n=>Fin q×Fin n) (partite q) (Robust.partClasses q) (Robust.Balanced q r)
    q r lam (q.choose r) hr rq lp 1 0 zero_lt_one (fun n=>n^(q-r)) (fun _=>True) h partite_star_host
    (fun _ _ hf=>(mem_partite.mp hf).1) (Eventually.of_forall (fun _=>by simp))
    (fun _ _ _ R ζ zn small=>R.partite_input hr lp zn small) (partite_abort hr rq lp) err ep
  exact all.mono (fun _ h=>h trivial)

theorem hitting_of_dependent
    (ordinaryInput : ∀q r lam,1≤r → r<q → 1≤lam → Dependent.OrdinaryInput q r lam)
    (partiteInput : ∀q r lam,1≤r → r<q → 1≤lam → Dependent.PartiteInput q r lam) : HittingTarget := by
  intro q r lam hr rq lp err ep
  apply eventually_atTop.mp
  exact (ordinary_hitting_of_dependent hr rq lp (ordinaryInput _ _ _ hr rq lp) err ep).and
    (partite_hitting_of_dependent hr rq lp (partiteInput _ _ _ hr rq lp) err ep)

end DesignThresholds.Process.Arrival
