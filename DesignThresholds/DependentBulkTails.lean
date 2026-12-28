module

public import DesignThresholds.DependentBulkLaw

@[expose] public section

/-! Simultaneous codegree upper tails and logarithmic main-degree caps
on an arbitrary positive or zero-mass exposure fibre. -/
noncomputable section
namespace DesignThresholds.Dependent
open Finset Bulk.Product Filter
open scoped Classical
variable {X E I : Type*} [Fintype E] [DecidableEq E]
variable {Ω : E→Type*} [∀i,Fintype (Ω i)]

def jointWeight (w : X→ℝ) (L : Law Ω) (z : X×(∀i,Ω i)) := w z.1*∏i,L.p i (z.2 i)
def space (U : Finset X) (Ω : E→Type*) [∀i,Fintype (Ω i)] := U ×ˢ (univ : Finset (∀i,Ω i))
theorem joint_eq (w : X→ℝ) (U : Finset X) (L : Law Ω) (A : X→(∀i,Ω i)→Prop) :
    jointMass w U L A=mass (jointWeight w L) ((space U Ω).filter (fun z=>A z.1 z.2)) := by
  simp only [jointMass,mass,jointWeight,space,prob,sum_filter,sum_product,mul_sum]
  apply sum_congr rfl
  intro x _
  exact sum_congr rfl fun y _=>by split_ifs <;> simp

theorem full_mass (w : X→ℝ) (U : Finset X) (L : Law Ω) :
    mass (jointWeight w L) (space U Ω)=mass w U := by
  simp only [mass,space,jointWeight,sum_product,←mul_sum,←Fintype.prod_sum,L.total,prod_const_one,mul_one]

theorem mass_cover {w : X→ℝ} {U : Finset X} (nn : ∀x∈U,0≤w x) (T : Finset I) (A : X→Prop) (B : I→X→Prop)
    (cover : ∀x∈U,A x → ∃i∈T,B i x) :
    mass w (U.filter A)≤∑i∈T,mass w (U.filter (B i)) := by
  simp only [mass,sum_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro x hx
  have non (i : I) : 0≤(if B i x then w x else 0) := by split_ifs <;> first | exact nn x hx | rfl
  by_cases ha : A x
  · obtain ⟨i,hi,yes⟩ := cover x hx ha
    simpa only [ite_eq_left ha,ite_eq_left yes] using single_le_sum (s:=T) (fun j _=>non j) hi
  · simpa only [ite_eq_right ha] using sum_nonneg (s:=T) (fun j _=>non j)

theorem codegree_rate {A R : ℝ} (hR : 0≤R) (b : ℕ) (size : R<b) :
    ∀ᶠ n : ℕ in atTop,∀ {X E I : Type*} [Fintype E] [DecidableEq E] {Ω : E→Type*} [∀i,Fintype (Ω i)] {w : X→ℝ} {U : Finset X} (_nn : ∀x∈U,0≤w x) (L : Law Ω)
      (P : X→Finset E) {D : Finset E} {p t : ℝ} (_pp : 0≤p) (_tp : 0≤t)
      (_upper : Upper w U P D p) (aux : ∀i,Finset (Ω i)) (_small : ∀i,∑j∈aux i,L.p i j≤t)
      (pairs : Finset I) (lists : I→Finset E), (∀i∈pairs,lists i⊆D) →
      (∀i∈pairs,(p+t)*(lists i).card≤A*Real.log n/n) →
      jointMass w U L (fun x y=>∃i∈pairs,b≤((P x∪sampled aux y)∩lists i).card)≤
        pairs.card*(mass w U*(n:ℝ)^(-R)) := by
  filter_upwards [codegree_tilt A R hR b size] with n ready
  intro X E I _ _ Ω _ w U nn L P D p t pp tp upper aux small pairs lists sub mean
  let all := space U Ω
  let W := jointWeight w L
  let H (z : X×(∀i,Ω i)) := P z.1∪sampled aux z.2
  have pos : ∀z∈all,0≤W z := fun z hz=>mul_nonneg (nn z.1 (mem_product.mp hz).1) (prod_nonneg fun i _=>L.nonneg i _)
  have joint : Upper W all H D (p+t) := by
    intro J inc
    rw [show mass W all=mass w U from full_mass ..]
    convert joint_union_moment nn L P D pp upper aux small J inc using 1
    rw [joint_eq]
    congr 1
    ext z;simp [H,all]
  obtain ⟨tilt,sp,bound⟩ := ready
  apply (joint_cover nn L pairs _ (fun i x y=>b≤((P x∪sampled aux y)∩lists i).card) (fun _ _ _ ev=>ev)).trans
  apply (sum_le_sum (g:=fun _=>mass w U*(n:ℝ)^(-R)) ?_).trans_eq (by simp)
  intro i hi
  have bad := list_tail pos joint (add_nonneg pp tp) (sub i hi) (u:=(b:ℝ)) sp
  have rate := bound _ (mul_nonneg (add_nonneg pp tp) (Nat.cast_nonneg _)) (mean i hi)
  rw [←mul_assoc] at rate
  rw [joint_eq]
  convert bad.trans (mul_le_mul_of_nonneg_left rate (mass_nonneg pos)) using 1
  · congr 1
    ext z;simp [H,all]
  · rw [show mass W all=mass w U from full_mass ..]

end DesignThresholds.Dependent
