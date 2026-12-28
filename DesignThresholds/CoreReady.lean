module

public import DesignThresholds.HistoryFinish
public import DesignThresholds.BandRates
public import DesignThresholds.CoreBudget

@[expose] public section

/-! The main-law hypotheses of Proposition 16 on an actual low-face history. -/
noncomputable section
namespace DesignThresholds.Process.Arrival
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V]
variable {Q F L : Finset (Finset V)} {y : Q→Mark}

theorem core_ready {r s d D n lam : ℕ} {c b : ℝ} {P : Rates}
    (host : StarHost Q F r d D (n^(s-1))) (shape : ∀e∈F,e.card=r)
    (core : P.core=rate s n c (r-1/32))
    (budget : ∀ J : ℕ,(J:ℝ)≤(n:ℝ)^(1/4:ℝ) →
      let m := (n:ℝ)^s/(2*c)
      m+J*(n^(s-1):ℕ)+(1/(4*c))*(n:ℝ)^s≤D ∧ 32≤P.core*m ∧ (⌈b*Real.log n⌉₊:ℝ)≤3*(P.core*m)/4)
    (half : (b/2)*Real.log n≤((⌈b*Real.log n⌉₊-1:ℕ):ℝ))
    (hist : GoodHistory Q F L r n lam ⌈b*Real.log n⌉₊ y) (R : LowRepair Q F L lam) :
    let A := Q\L.biUnion (star Q)
    let U := configs A (F\L) (star Q) (need Q L ⌈b*Real.log n⌉₊ y)
    let w := fun H=>Bernoulli.weight A H P.core
    (∀x∈U,0≤w x) ∧ (∀x∈U,x⊆Q) ∧
      Dependent.Exposure w U id Q (Dependent.starFamily Q F) ((1/(4*c))*(n:ℝ)^s)
        (((2:ℝ)^d*(c*(r-1/32)))*Real.log n/(n:ℝ)^s) ∧
      (∀x∈U,0<w x → ∀e∈F,0<R.residual e → (b/2)*Real.log n≤degree x e) := by
  intro A U w
  obtain ⟨room,large,small⟩ := budget L.card hist.small
  refine ⟨fun _ _=>Bernoulli.weight_nonneg P.core_nn P.core_le,?_,?_,?_⟩
  · intro x hx
    exact (mem_powerset.mp (mem_filter.mp hx).1).trans sdiff_subset
  · have bound := physical_core_exposure host shape hist.low (need Q L ⌈b*Real.log n⌉₊ y)
      ⌈b*Real.log n⌉₊ (fun _ _=>Nat.sub_le ..) P.core_nn P.core_le ((n:ℝ)^s/(2*c)) room large small
    have eq : (2:ℝ)^d*P.core=((2:ℝ)^d*(c*(r-1/32)))*Real.log n/(n:ℝ)^s := by rw [core];unfold rate;ring
    simpa only [eq] using bound
  · intro x hx _ e ef pos
    exact half.trans (Nat.cast_le.mpr (hist.config_degrees shape R x hx e ef pos))

end DesignThresholds.Process.Arrival
