module

public import DesignThresholds.ArrivalBands
public import DesignThresholds.UpperSampleBudget
public import DesignThresholds.DependentInput

@[expose] public section

/-! Choose the auxiliary and core marks before the first arrival cut.
The auxiliary coefficient is the one supplied by the dependent theorem. -/
noncomputable section
namespace DesignThresholds.Process.Arrival
open Finset Filter
open scoped Classical

structure Rates where
  core : ℝ
  aux : ℝ
  early : ℝ
  late : ℝ
  core_nn : 0≤core
  core_le : core≤1
  aux_nn : 0≤aux
  aux_le : aux≤1
  room : core+aux-core*aux≤early
  bands : early≤late
  late_le : late≤1

def Rates.weight (P : Rates) := markMass P.core P.aux P.early P.late
theorem Rates.nonneg (P : Rates) (o : Mark) : 0≤P.weight o :=
  mark_nonneg P.core_nn P.core_le P.aux_nn P.aux_le P.room P.bands P.late_le o
theorem Rates.total (P : Rates) : ∑o,P.weight o=1 := mark_total ..
def Rates.law (P : Rates) (E : Type) : Bulk.Product.Law (fun _ : E=>Mark) :=
  ⟨fun _=>P.weight,fun _=>P.nonneg,fun _=>P.total⟩

theorem Rates.marginals (P : Rates) :
    (∑o∈univ.filter (fun z : Mark=>z.1=true),P.weight o)=P.core ∧
    (∑o∈univ.filter (fun z : Mark=>z.2.2=.early),P.weight o)=P.early ∧
    (∑o∈univ.filter (fun z : Mark=>z.2.2≠.later),P.weight o)=P.late := by
  simp only [sum_filter,Rates.weight]
  refine ⟨?_,band_masses ..⟩
  simp [Fintype.sum_prod_type,band_sum,markMass,bitMass]
  ring

theorem choose_rates {r s : ℕ} (rp : 1≤r) (sp : 0<s) {c C : ℝ} (cp : 0<c) (Cp : 0<C) :
    ∀ᶠ n : ℕ in atTop,∃P : Rates,P.core=rate s n c (r-1/32) ∧ P.aux=Dependent.auxiliaryRate s n C ∧
      P.early=rate s n c (r-1/64) ∧ P.late=rate s n c (r+1/32) := by
  have pos : 0<(r:ℝ)-1/32 := by
    have h : (1:ℝ)≤r := by exact_mod_cast rp
    linarith only [h]
  filter_upwards [ArmLists.scale_small (show 0<c/(64*C) by positivity),
    Bulk.log_rate_small (c*(r+1/32)) zero_lt_one,eventually_ge_atTop (1:ℕ)] with n low cap hn
  let p := rate s n c (r-1/32)
  let a := Dependent.auxiliaryRate s n C
  let early := rate s n c (r-1/64)
  let late := rate s n c (r+1/32)
  have np : 0<(n:ℝ) := Nat.cast_pos.mpr (by omega)
  have ln := Real.log_nonneg (Nat.one_le_cast.mpr hn)
  have pn : 0≤p := div_nonneg (mul_nonneg (mul_nonneg cp.le pos.le) ln) (pow_nonneg np.le _)
  have an : 0≤a := div_nonneg (mul_nonneg Cp.le (Nat.cast_nonneg _)) (pow_nonneg np.le _)
  have compare : early≤late := by
    apply div_le_div_of_nonneg_right _ (pow_nonneg np.le s)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) cp.le) ln
  have sum : p+a≤early := by
    dsimp only [p,a,early,rate,Dependent.auxiliaryRate];rw [←add_div]
    apply div_le_div_of_nonneg_right _ (pow_nonneg np.le s)
    have extra := mul_le_mul_of_nonneg_left low.2 Cp.le
    have adjust : C*(c/(64*C)*Real.log n)=c/64*Real.log n := by field_simp
    rw [adjust] at extra;linarith only [extra]
  have one : late≤1 := cap s sp
  have joint := sum.trans (compare.trans one)
  exact ⟨⟨p,a,early,late,pn,by linarith only [an,joint],an,by linarith only [pn,joint],(sub_le_self _ (mul_nonneg pn an)).trans sum,compare,one⟩,rfl,rfl,rfl,rfl⟩

end DesignThresholds.Process.Arrival
