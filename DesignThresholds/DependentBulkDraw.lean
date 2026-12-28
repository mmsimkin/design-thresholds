module

public import DesignThresholds.DependentAvailability
public import DesignThresholds.BulkJoint

@[expose] public section

/-! On a fixed main fibre the physical main bits are prescribed. Marking them
does not change an auxiliary label, action, or exceptional-degree test. -/
noncomputable section
namespace DesignThresholds.Dependent
open Finset Bulk Bulk.Draw Bulk.Product
open scoped Classical
variable {X E F C : Type*} [Fintype E] [DecidableEq E] [DecidableEq F] [DecidableEq C]

def mark {A : E→Type*} (M : Finset E) (y : ∀i,Outcome (A i)) (i : E) : Outcome (A i) :=
  (decide (i∈M),(y i).2)

theorem mark_main {A : E→Type*} (M : Finset E) (y : ∀i,Outcome (A i)) : ActionWeights.mainSample (mark M y)=M := by
  ext i; simp [ActionWeights.mainSample,mark]

theorem mark_aux {A : E→Type*} (M : Finset E) (y : ∀i,Outcome (A i)) :
    ActionWeights.auxSample (mark M y)=ActionWeights.auxSample y := rfl

variable {bd : E→Finset F} {U : Finset C} {face : C→F} {Y : Finset F}

theorem mark_bad (W : ActionWeights (fun i=>Action (bd i) (Draw.fiber U face) face Y)) (v : F→C)
    (u : ℝ) (M : Finset E) (y : ∀i,Outcome (Action (bd i) (Draw.fiber U face) face Y)) :
    badFaces W v u (mark M y)=badFaces W v u y := by
  ext f
  simp only [badFaces,mem_filter,Exceptional]
  have eq (c : C) (a : Fin 3) : Product.degree (flagEdge v a) c (mark M y)=Product.degree (flagEdge v a) c y := by
    unfold Product.degree
    apply sum_congr rfl
    intro i _
    by_cases two : a=2 <;> simp only [flagEdge,two,if_true,if_false] <;> rfl
  simp only [eq]

theorem main_upper_restrict {w : X→ℝ} {A : Finset X} {P : X→Finset E} {D : Finset E} {p : ℝ}
    (nn : ∀x∈A,0≤w x) (pp : 0≤p) (upper : Upper w A P D p) (S : Finset E) (inc : S⊆D) :
    Upper w A (fun x=>P x∩S) univ p := by
  intro J _
  by_cases mem : J⊆S
  · convert upper J (mem.trans inc) using 2
    ext x
    simp [subset_inter_iff,mem]
  · have no (x : X) : ¬J⊆P x∩S := fun yes=>mem (yes.trans inter_subset_right)
    simp only [no,filter_false,mass,sum_empty]
    exact mul_nonneg (sum_nonneg nn) (pow_nonneg pp _)

def auxTest {A : Type*} [Fintype A] : Finset (Outcome A) := univ.filter fun o=>o.2.isSome=true

omit [DecidableEq E] in
theorem sampled_aux {A : E→Type*} [∀i,Fintype (A i)] (x : ∀i,Outcome (A i)) :
    Product.sampled (fun i=>auxTest (A:=A i)) x=ActionWeights.auxSample x := by
  ext i;simp [Product.sampled,auxTest,ActionWeights.auxSample]

omit [Fintype E] [DecidableEq E] in
theorem aux_mass {A : E→Type*} [∀i,Fintype (A i)] (W : ActionWeights A) (i : E) :
    (∑o∈auxTest,W.law.p i o)=W.aux i := by
  simp only [auxTest,sum_filter,ActionWeights.law]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  simp [ActionWeights.auxMass,ActionWeights.bitMass,Fintype.sum_option,← Finset.mul_sum]
  ring

end DesignThresholds.Dependent
