module

public import DesignThresholds.MarkedCoordinates
public import DesignThresholds.Expectation

@[expose] public section

/-! Integrate the untouched core and auxiliary samples independently on a
fixed physical history. The mass of the history is kept explicit. -/
noncomputable section
namespace DesignThresholds.Process.Arrival
open Finset Bulk.Product
open scoped Classical
variable {E : Type} [DecidableEq E] {Q : Finset E}

private theorem sum_by_value {X I : Type} [DecidableEq I] (U : Finset X) (values : Finset I) (key : X→I) (w : X→ℝ)
    (within : ∀x∈U,key x∈values) (f : I→ℝ) :
    (∑x∈U,w x*f (key x))=∑i∈values,(∑x∈U.filter (fun x=>key x=i),w x)*f i := by
  rw [←sum_fiberwise_of_maps_to within (g:=key) (f:=fun x=>w x*f (key x))]
  apply sum_congr rfl;intro i _
  rw [sum_mul]
  apply sum_congr rfl;intro x hx;rw [(mem_filter.mp hx).2]

theorem flags_inside (D : Finset E) (x : Q→Mark) (bit : Mark→Bool) : flags D x bit⊆D := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
  exact (mem_filter.mp (mem_filter.mp hj).1).2

theorem history_law (H : Finset E) (y : Q→Mark) (ev : Finset E→Finset E→Prop)
    {c a m l : ℝ} (cp : 0≤c) (cu : c≤1) (ap : 0≤a) (au : a≤1) (room : c+a-c*a≤m) (late : m≤l) (lu : l≤1) :
    let D := Q\H
    let law : Law (fun _ : Q=>Mark) := ⟨fun _=>markMass c a m l,fun _=>mark_nonneg cp cu ap au room late lu,fun _=>mark_total ..⟩
    prob law (fun x=>pinned H y x ∧ ev (flags D x Prod.fst) (flags D x (fun z=>z.2.1)))=
      (∏i∈observed Q H,markMass c a m l (y i))*
        Bernoulli.expect D c (fun C=>Bernoulli.prob D a (ev C)) := by
  intro D law
  let inputs := D.powerset ×ˢ D.powerset
  let tag (x : Q→Mark) := (flags D x Prod.fst,flags D x (fun z=>z.2.1))
  let atom (x : Q→Mark) := if pinned H y x then ∏i,law.p i (x i) else 0
  let f (i : Finset E × Finset E) : ℝ := if ev i.1 i.2 then 1 else 0
  have group := sum_by_value univ inputs tag atom (fun x _=>mem_product.mpr
    ⟨mem_powerset.mpr (flags_inside ..),mem_powerset.mpr (flags_inside ..)⟩) f
  have single (i : Finset E×Finset E) (hi : i∈inputs) :
      (∑x∈univ.filter (fun x=>tag x=i),atom x)=
      (∏j∈observed Q H,markMass c a m l (y j))*Bernoulli.weight D i.1 c*Bernoulli.weight D i.2 a := by
    apply Eq.trans _ (history_point H i.1 i.2 (mem_powerset.mp (mem_product.mp hi).1)
      (mem_powerset.mp (mem_product.mp hi).2) y cp cu ap au room late lu)
    rw [sum_filter];unfold prob;apply sum_congr rfl;intro x _
    by_cases z : tag x=i
    · simp only [z,if_true,atom]
      have eq := congrArg Prod.fst z;have eq' := congrArg Prod.snd z
      change flags D x Prod.fst=i.1 at eq
      change flags D x (fun z=>z.2.1)=i.2 at eq'
      dsimp only [D] at eq eq'
      simp only [eq,eq',and_self,and_true,law]
    · have no : ¬(flags D x Prod.fst=i.1 ∧ flags D x (fun z=>z.2.1)=i.2) := fun h=>z (Prod.ext h.1 h.2)
      dsimp only [D] at no
      simp [z,no]
  calc
    _ = ∑x,atom x*f (tag x) := by
      unfold prob;apply sum_congr rfl;intro x _
      by_cases seen : pinned H y x <;> by_cases hit : ev (flags D x Prod.fst) (flags D x (fun z=>z.2.1)) <;> simp [atom,f,tag,seen,hit]
    _ = _ := group
    _ = _ := by
      apply Eq.trans (sum_congr rfl (fun i hi=>congrArg (·*f i) (single i hi))) _
      rw [sum_product]
      unfold Bernoulli.expect
      rw [mul_sum]
      apply sum_congr rfl;intro C _
      unfold Bernoulli.prob
      dsimp only
      rw [sum_filter,←mul_assoc,mul_sum]
      apply sum_congr rfl;intro A _
      by_cases ok : ev C A <;> simp [f,ok]

end DesignThresholds.Process.Arrival
