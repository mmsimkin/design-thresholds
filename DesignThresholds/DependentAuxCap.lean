module

public import DesignThresholds.DependentAvailability
public import DesignThresholds.BulkScale

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! The forbidden repair list consists of the ineligible physical rows and
the independent auxiliary rows. The latter cost only logarithmically many
per face on the stated high-probability event. -/
noncomputable section
namespace DesignThresholds.Dependent
open Finset Bulk Bulk.Product Filter
open scoped Classical
variable {E I : Type*} [Fintype E] [DecidableEq E]
variable {Ω : E→Type*} [∀i,Fintype (Ω i)]

def onList (S : Finset E) (aux : ∀i,Finset (Ω i)) (i : E) := if i∈S then aux i else ∅

omit [∀i,Fintype (Ω i)] in
theorem onList_sample (S : Finset E) (aux : ∀i,Finset (Ω i)) (y : ∀i,Ω i) :
    sampled (onList S aux) y=S∩sampled aux y := by
  ext i;by_cases m : i∈S <;> simp [sampled,onList,m]

theorem onList_mean (L : Law Ω) (S : Finset E) (aux : ∀i,Finset (Ω i)) :
    countMean L (onList S aux)=∑i∈S,∑o∈aux i,L.p i o := by
  unfold countMean
  rw [←inter_univ S,inter_comm,←filter_mem_eq_inter,sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases m : i∈S <;> simp [m,onList]

theorem aux_degree_cap (L : Law Ω) (aux : ∀i,Finset (Ω i)) (tests : Finset I) (slots : I→Finset E)
    {A R : ℝ} {n : ℕ} (np : 1≤n) (mean : ∀j∈tests,∑i∈slots j,∑o∈aux i,L.p i o≤A*Real.log n) :
    prob L (fun y=>∃j∈tests,mainCap A R*Real.log n<((slots j∩sampled aux y).card:ℝ))≤
      tests.card*(n:ℝ)^(-R) := by
  have np' : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have cap := simultaneous_counts L tests (fun j=>onList (slots j) aux) (fun _=>1) (fun _=>mainCap A R*Real.log n)
    (fun j y=>mainCap A R*Real.log n<((slots j∩sampled aux y).card:ℝ))
    (fun j _ y high=>by simpa only [one_mul,onList_sample] using high.le)
  apply cap.trans
  apply (sum_le_sum (g:=fun _=>(n:ℝ)^(-R)) ?_).trans_eq (by simp)
  intro j hj
  rw [Real.rpow_def_of_pos np',onList_mean]
  apply Real.exp_le_exp.mpr
  have bound := mul_le_mul_of_nonneg_left (mean j hj) (sub_nonneg.mpr (Real.one_le_exp (by norm_num : (0:ℝ)≤1)))
  dsimp only [mainCap];linarith only [bound]

end DesignThresholds.Dependent
