module

public import DesignThresholds.DependentDegreeCap

@[expose] public section

/-! Lists excluded at a clean face can depend on the independent auxiliary
experiment. The conditional main moment bound pays for those lists. -/
noncomputable section
namespace DesignThresholds.Dependent
open Finset Bulk Bulk.Product Filter
open scoped Classical
variable {X E I : Type*} [Fintype E] [DecidableEq E]
variable {Ω : E→Type*} [∀i,Fintype (Ω i)]

theorem joint_swap (w : X→ℝ) (U : Finset X) (L : Law Ω) (A : X→(∀i,Ω i)→Prop) :
    jointMass w U L A=∑y : ∀i,Ω i,(∏i,L.p i (y i))*mass w (U.filter (fun x=>A x y)) := by
  simp only [jointMass,prob,mul_sum,mass,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  by_cases h : A x y <;> simp [h,mul_comm]

theorem aux_good_bound {w : X→ℝ} {U : Finset X} (L : Law Ω) (nn : ∀x∈U,0≤w x)
    (A : X→(∀i,Ω i)→Prop) (G : (∀i,Ω i)→Prop) {ε : ℝ} (ep : 0≤ε)
    (good : ∀y,G y → mass w (U.filter (fun x=>A x y))≤mass w U*ε) :
    jointMass w U L A≤mass w U*(ε+prob L (fun y=>¬G y)) := by
  rw [joint_swap,mul_add]
  have total : (∑y : ∀i,Ω i,∏i,L.p i (y i))=1 := by rw [←Fintype.prod_sum];simp [L.total]
  conv_rhs => arg 1;rw [←one_mul (mass w U*ε),←total,sum_mul]
  simp only [prob,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro y _
  have yn : 0≤∏i,L.p i (y i) := prod_nonneg fun i _=>L.nonneg i _
  by_cases ok : G y
  · simpa only [ok,not_true_eq_false,if_false,mul_zero,add_zero] using mul_le_mul_of_nonneg_left (good y ok) yn
  · have bounded : mass w (U.filter (fun x=>A x y))≤mass w U :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun x hx _=>nn x hx)
    have zero := mul_nonneg yn (mul_nonneg (mass_nonneg nn) ep)
    simp only [ok,not_false_eq_true,if_true]
    linarith only [mul_le_mul_of_nonneg_left bounded yn,zero, mul_comm (mass w U) (∏i,L.p i (y i))]

theorem available_degree {G : Type*} [DecidableEq G] {w : X→ℝ} {U : Finset X} (L : Law Ω) (P : X→Finset G)
    (D : Finset G) (targets : Finset I) (slots : I→Finset G) (banned : (∀i,Ω i)→I→Finset G)
    {n s : ℕ} (np : 1≤n) {b a K avail : ℝ} (bp : 0<b) (ap : 0≤a) (kp : 0<K)
    (nn : ∀x∈U,0≤w x) (upper : Upper w U P D (K*Real.log n/(n:ℝ)^s))
    (minimum : ∀x∈U,0<w x → ∀i∈targets,avail≤((P x∩slots i).card:ℝ))
    (inc : ∀y i,i∈targets → banned y i⊆D) :
    jointMass w U L (fun x y=>∃i∈targets,(((P x∩slots i)\banned y i).card:ℝ)≤avail-b*Real.log n)≤
      mass w U*(targets.card*(n:ℝ)^(-a)+prob L (fun y=>∃i∈targets,
        lossListCutoff b a K*(n:ℝ)^s<((banned y i).card:ℝ))) := by
  let G (y : ∀i,Ω i) := ∀i∈targets,((banned y i).card:ℝ)≤lossListCutoff b a K*(n:ℝ)^s
  have eq : (fun y=>¬G y)=(fun y=>∃i∈targets,lossListCutoff b a K*(n:ℝ)^s<((banned y i).card:ℝ)) := by
    funext y; simp [G]
  rw [←eq]
  apply aux_good_bound L nn _ G (by positivity)
  intro y good
  let A (x : X) := ∃i∈targets,(((P x∩slots i)\banned y i).card:ℝ)≤avail-b*Real.log n
  convert_to mass w (U.filter A)≤mass w U*(targets.card*(n:ℝ)^(-a))
  · congr 1;ext x;simp [A]
  have positive : mass w (U.filter A)=mass w (U.filter (fun x=>A x ∧ 0<w x)) := by
    simp only [mass,sum_filter]
    apply sum_congr rfl
    intro x hx
    by_cases pos : 0<w x
    · simp [pos]
    · simp [le_antisymm (le_of_not_gt pos) (nn x hx)]
  rw [positive]
  have hcover (x : X) (hx : x∈U) : A x ∧ 0<w x → ∃i∈targets,b*Real.log n≤((P x∩banned y i).card:ℝ) := by
    rintro ⟨⟨i,hi,few⟩,pos⟩
    refine ⟨i,hi,?_⟩
    have eq := card_sdiff_add_card_inter (P x∩slots i) (banned y i)
    have bound := card_le_card (show (P x∩slots i)∩banned y i⊆P x∩banned y i from inter_subset_inter inter_subset_left Subset.rfl)
    have big := minimum x hx pos i hi
    have eq' := congrArg (fun v : ℕ=>(v:ℝ)) eq
    push_cast at eq'
    linarith only [few,big,Nat.cast_le (α:=ℝ).mpr bound,eq']

  have bound := mass_cover nn targets (fun x=>A x ∧ 0<w x) (fun i x=>b*Real.log n≤((P x∩banned y i).card:ℝ)) hcover
  convert (bound.trans ?_) using 1
  · congr 1;ext x;simp
  · apply (sum_le_sum (g:=fun _=>mass w U*(n:ℝ)^(-a)) (fun i hi=>lose_list bp ap kp np nn upper (inc y i hi) (good i hi))).trans_eq
    simp [mul_left_comm]

end DesignThresholds.Dependent
