module

public import DesignThresholds.DependentExposure
public import DesignThresholds.BulkCountRates

@[expose] public section

/-! Conditional joint moments on physical main blocks and independent
categorical auxiliary actions. Zero-mass main histories are included. -/
noncomputable section
namespace DesignThresholds.Dependent
open Finset Bulk.Product
open scoped Classical
variable {X E I : Type*} [Fintype E] [DecidableEq E]
variable {Ω : E→Type*} [∀i,Fintype (Ω i)]

def jointMass (w : X→ℝ) (U : Finset X) (L : Law Ω) (A : X→(∀i,Ω i)→Prop) :=
  ∑x∈U,w x*prob L (A x)

theorem joint_cover {w : X→ℝ} {U : Finset X} (nn : ∀x∈U,0≤w x) (L : Law Ω)
    (tests : Finset I) (A : X→(∀i,Ω i)→Prop) (B : I→X→(∀i,Ω i)→Prop)
    (cover : ∀x∈U,∀y,A x y → ∃i∈tests,B i x y) :
    jointMass w U L A≤∑i∈tests,jointMass w U L (B i) := by
  unfold jointMass
  rw [sum_comm]
  apply sum_le_sum
  intro x hx
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (prob_cover L tests _ _ (cover x hx)) (nn x hx)

theorem joint_rect (w : X→ℝ) (U : Finset X) (L : Law Ω) (A : X→Prop) (B : (∀i,Ω i)→Prop) :
    jointMass w U L (fun x y=>A x ∧ B y)=mass w (U.filter A)*prob L B := by
  unfold jointMass mass
  rw [sum_mul,sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases h : A x
  · simp only [h,true_and,if_true]
  · simp [h,prob]
theorem joint_union_moment {w : X→ℝ} {U : Finset X} (nn : ∀x∈U,0≤w x) (L : Law Ω)
    (P : X→Finset E) (D : Finset E) {p t : ℝ} (pp : 0≤p)
    (upper : Upper w U P D p) (aux : ∀i,Finset (Ω i)) (small : ∀i,∑j∈aux i,L.p i j≤t)
    (J : Finset E) (inc : J⊆D) :
    jointMass w U L (fun x y=>J⊆P x∪sampled aux y)≤mass w U*(p+t)^J.card := by
  let B (S : Finset E) (x : X) (y : ∀i,Ω i) := S⊆P x ∧ cylinder (J\S) aux y
  have cover := joint_cover nn L J.powerset (fun x y=>J⊆P x∪sampled aux y) B (by
    intro x _ y sub
    refine ⟨J∩P x,mem_powerset.mpr inter_subset_left,inter_subset_right,?_⟩
    intro i hi
    have hj := (mem_sdiff.mp hi).1
    exact (mem_filter.mp ((mem_union.mp (sub hj)).resolve_left fun hm=>(mem_sdiff.mp hi).2 (mem_inter.mpr ⟨hj,hm⟩))).2)
  apply cover.trans
  rw [show (p+t)^J.card=∑S∈J.powerset,p^S.card*t^(J.card-S.card) from (sum_pow_mul_eq_add_pow p t J).symm,Finset.mul_sum]
  apply sum_le_sum
  intro S hs
  have sub := mem_powerset.mp hs
  dsimp only [B]
  rw [joint_rect,prob_cylinder,←mul_assoc]
  have cn : 0≤cylinderMass L (J\S) aux := prod_nonneg fun i _=>sum_nonneg fun j _=>L.nonneg i j
  have cb : cylinderMass L (J\S) aux ≤ t^(J.card-S.card) := by
    calc _ ≤ ∏_i∈J\S,t := Finset.prod_le_prod₀ (fun i _=>sum_nonneg fun j _=>L.nonneg i j) (fun i _=>small i)
         _ = _ := by simp [card_sdiff_of_subset sub]
  convert mul_le_mul (upper S (sub.trans inc)) cb cn (mul_nonneg (mass_nonneg nn) (pow_nonneg pp _)) using 3
  ext x
  simp


end DesignThresholds.Dependent
