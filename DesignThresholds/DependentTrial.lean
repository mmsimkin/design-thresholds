module

public import DesignThresholds.DependentExposure
public import DesignThresholds.PivotHistory

@[expose] public section

/-! Disintegrate the dependent main sample and the independent auxiliary at the
same chronological pivot. A fixed exceptional event on the main sample may be
charged once, without conditioning the residual law on future observations. -/
noncomputable section
namespace DesignThresholds.Dependent
open Finset Bernoulli Precover
open scoped Classical
variable {Ω E I S : Type*} [DecidableEq E]

def mixed (w : Ω→ℝ) (U : Finset Ω) (Q : Finset E) (p : ℝ) (g : Ω→Finset E→ℝ) :=
  ∑x∈U,w x*expect Q p (g x)

theorem mass_parts (w : Ω→ℝ) (U : Finset Ω) (P : Ω→Finset E) (A : Finset E) :
    (∑v∈A.powerset,mass w (fiber U P A v))=mass w U := by
  exact sum_fiberwise_of_maps_to (g:=fun x=>P x∩A) (fun _ _=>mem_powerset.mpr inter_subset_right) w

theorem mixed_split (w : Ω→ℝ) (U : Finset Ω) (P : Ω→Finset E) {A Q : Finset E} (inc : A⊆Q)
    (p : ℝ) (g : Ω→Finset E→ℝ) :
    mixed w U Q p g=∑v∈A.powerset,expect A p (fun H=>mixed w (fiber U P A v) (Q\A) p (fun x K=>g x (H∪K))) := by
  let B := Q\A
  have eq : A∪B=Q := union_sdiff_of_subset inc
  rw [mixed,←sum_fiberwise_of_maps_to (t:=A.powerset) (g:=fun x=>P x∩A)
    (fun x (_ : x∈U)=>mem_powerset.mpr inter_subset_right)]
  apply sum_congr rfl
  intro v _
  simp only [mixed,expect_sum,expect_const_mul]
  apply sum_congr rfl
  intro x _
  apply congrArg (w x*·)
  calc expect Q p (g x) = expect (A∪B) p (g x) := by rw [eq]
       _ = _ := expect_union A B disjoint_sdiff p (g x)

theorem mixed_constant (w : Ω→ℝ) (U : Finset Ω) (Q : Finset E) (p c : ℝ) :
    mixed w U Q p (fun _ _=>c)=mass w U*c := by simp only [mixed,Bernoulli.expect_const,mass,sum_mul]

theorem mixed_mono {w : Ω→ℝ} {U : Finset Ω} (nn : ∀x∈U,0≤w x) (Q : Finset E)
    {p : ℝ} (pn : 0≤p) (p1 : p≤1) {g h : Ω→Finset E→ℝ} (le : ∀x∈U,∀ H⊆Q,g x H≤h x H) :
    mixed w U Q p g≤mixed w U Q p h :=
  sum_le_sum fun x hx=>mul_le_mul_of_nonneg_left (expect_mono _ pn p1 (le x hx)) (nn x hx)

theorem mixed_congr (w : Ω→ℝ) (U : Finset Ω) (Q : Finset E) (p : ℝ) {g h : Ω→Finset E→ℝ}
    (eq : ∀x∈U,∀ H⊆Q,g x H=h x H) : mixed w U Q p g=mixed w U Q p h :=
  sum_congr rfl fun x hx=>congrArg (w x*·) (expect_congr p (eq x hx))

theorem mixed_past (w : Ω→ℝ) (U : Finset Ω) (P : Ω→Finset E) (A : Finset E) (p : ℝ)
    (g : Ω→Finset E→ℝ) :
    mixed w U A p g=∑v∈A.powerset,expect A p (fun H=>∑x∈fiber U P A v,w x*g x H) := by
  rw [mixed,←sum_fiberwise_of_maps_to (t:=A.powerset) (g:=fun x=>P x∩A)
    (fun x (_ : x∈U)=>mem_powerset.mpr inter_subset_right)]
  simp only [expect_sum,expect_const_mul,fiber]

def Conditional (T : PivotTrial I E S) (w : Ω→ℝ) (P : Ω→Finset E) (safe : Ω→Prop)
    (p : ℝ) (δ : I→ℝ) : List I → Finset Ω → Finset E → S → Prop
  | [],_,_,_ => True
  | i::L,U,Q,s =>
    let A := T.pool Q i
    mixed w U A p (fun x H=>if safe x ∧ T.fails i s ((P x∩A)∪H) then 1 else 0)≤mass w U*δ i ∧
      ∀ v⊆A,∀ H⊆A,¬ T.fails i s (v∪H) → Conditional T w P safe p δ L (fiber U P A v) (Q\A) (T.advance i s (v∪H))

theorem pivot_failure_bound (T : PivotTrial I E S) (w : Ω→ℝ) (P : Ω→Finset E) (safe : Ω→Prop)
    (δ : I→ℝ) {p : ℝ} (pn : 0≤p) (p1 : p≤1) (L : List I) (U : Finset Ω) (Q : Finset E) (s : S)
    (nn : ∀x∈U,0≤w x) (nonnegative : ∀i∈L,0≤δ i) (valid : Conditional T w P safe p δ L U Q s) :
    mixed w U Q p (fun x H=>if safe x ∧ T.bad L Q s ((P x∩Q)∪H) then 1 else 0)≤mass w U*(L.map δ).sum := by
  induction L generalizing U Q s with
  | nil =>
    simp only [PivotTrial.bad,and_false,if_false,mixed_constant,List.map_nil,List.sum_nil,mul_zero,le_refl]
  | cons i L ih =>
    let A := T.pool Q i
    let B := Q\A
    let d := (L.map δ).sum
    have inc : A⊆Q := filter_subset .. 
    have dn : 0≤d := List.sum_nonneg (by
      intro a ha;obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha; exact nonnegative j (List.mem_cons_of_mem _ hj))
    let cost := fun x H=>if safe x ∧ T.fails i s ((P x∩A)∪H) then (1:ℝ) else 0
    let bad := fun x H=>if safe x ∧ T.bad (i::L) Q s ((P x∩Q)∪H) then (1:ℝ) else 0
    have each (v : Finset E) (hv : v⊆A) (H : Finset E) (hh : H⊆A) :
        mixed w (fiber U P A v) B p (fun x K=>bad x (H∪K))≤
          (∑x∈fiber U P A v,w x*cost x H)+mass w (fiber U P A v)*d := by
      let V := fiber U P A v
      have vn : ∀x∈V,0≤w x := fun x hx=>nn x (mem_filter.mp hx).1
      have step (x : Ω) (hx : x∈V) (K : Finset E) (hk : K⊆B) :
          T.bad (i::L) Q s ((P x∩Q)∪(H∪K)) ↔
          T.fails i s (v∪H) ∨ T.bad L B (T.advance i s (v∪H)) ((P x∩B)∪K) := by
        have val : P x∩A=v := (mem_filter.mp hx).2
        have prior : ((P x∩Q)∪(H∪K))∩A=v∪H := by
          ext e
          have eq (e) : e∈v ↔ e∈P x ∧ e∈A := by rw [←val,mem_inter]
          simp only [mem_inter,mem_union,eq]
          have hk' := fun he : e∈K=>(mem_sdiff.mp (hk he)).2
          have inQ := @inc e
          have inA := @hh e
          tauto
        have fresh : ((P x∩Q)∪(H∪K))\A=(P x∩B)∪K := by
          ext e
          simp only [B,mem_inter,mem_union,mem_sdiff]
          have hk' := fun he : e∈K=>(mem_sdiff.mp (hk he)).2
          have inA := @hh e
          tauto
        change (T.fails i s ((((P x∩Q)∪(H∪K))∩A)) ∨ T.bad L B (T.advance i s ((((P x∩Q)∪(H∪K))∩A))) (((P x∩Q)∪(H∪K))\A)) ↔ _
        rw [prior,fresh]
      by_cases failed : T.fails i s (v∪H)
      · have eq : mixed w V B p (fun x K=>bad x (H∪K))=∑x∈V,w x*cost x H := by
          unfold mixed
          apply sum_congr rfl
          intro x hx
          apply congrArg (w x*·)
          apply (expect_congr p ?_).trans (Bernoulli.expect_const B p (cost x H))
          intro K hk
          simp only [bad,cost,step x hx K hk,or_iff_left_of_imp (fun _=>failed),(mem_filter.mp hx).2]
        rw [eq]
        exact le_add_of_nonneg_right (mul_nonneg (mass_nonneg vn) dn)
      · have eq := mixed_congr w V B p (g:=fun x K=>bad x (H∪K)) (h:=fun x K=>
            if safe x ∧ T.bad L B (T.advance i s (v∪H)) ((P x∩B)∪K) then 1 else 0)
            (fun x hx K hk=>by simp only [bad,step x hx K hk,failed,false_or])
        rw [eq]
        apply (ih V B _ vn (fun j hj=>nonnegative j (List.mem_cons_of_mem _ hj)) (valid.2 v hv H hh failed)).trans
        exact le_add_of_nonneg_left (sum_nonneg fun x hx=>mul_nonneg (vn x hx) (ite_nonneg zero_le_one le_rfl))
    change mixed w U Q p bad≤_
    rw [mixed_split w U P inc p bad]
    apply (sum_le_sum (fun v hv=>expect_mono A pn p1 (each v (mem_powerset.mp hv)))).trans
    simp only [expect_add,Bernoulli.expect_const,sum_add_distrib,←sum_mul,mass_parts,←mixed_past,List.map_cons,List.sum_cons,mul_add]
    exact add_le_add valid.1 le_rfl

/-- The exceptional outcomes are charged at their original mass, once for the
whole schedule. The step-by-step conditioning above observes only past bits. -/
theorem remove_exception (w : Ω→ℝ) (U : Finset Ω) (Q : Finset E) (safe : Ω→Prop)
    (bad : Ω→Finset E→Prop) {p : ℝ} (pn : 0≤p) (p1 : p≤1) (nn : ∀x∈U,0≤w x) :
    mixed w U Q p (fun x H=>if bad x H then 1 else 0)≤
      mass w (U.filter (fun x=>¬safe x))+mixed w U Q p (fun x H=>if safe x ∧ bad x H then 1 else 0) := by
  rw [mass,sum_filter,mixed,mixed,←sum_add_distrib]
  apply sum_le_sum
  intro x hx
  by_cases survives : safe x
  · simp [survives]
  · simp only [survives,not_false_eq_true,if_true,false_and,if_false,Bernoulli.expect_const,mul_zero,add_zero]
    apply le_trans (mul_le_mul_of_nonneg_left (expect_mono Q pn p1 (Y:=fun _=>1) (fun H _=>by split <;> norm_num)) (nn x hx))
    simp [Bernoulli.expect_const]

end DesignThresholds.Dependent
