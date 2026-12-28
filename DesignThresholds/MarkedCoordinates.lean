module

public import DesignThresholds.ArrivalBands
public import DesignThresholds.BulkProduct
public import DesignThresholds.Bernoulli

@[expose] public section

/-! Exact core and auxiliary point probabilities off a completely revealed history. -/
noncomputable section
namespace DesignThresholds.Process.Arrival
open Finset Bulk.Product
open scoped Classical
variable {E : Type} [DecidableEq E] {Q : Finset E}

def observed (Q D : Finset E) : Finset Q := univ.filter (fun i=>i.val∈D)
def flags (D : Finset E) (x : Q→Mark) (bit : Mark→Bool) :=
  ((observed Q D).filter (fun i=>bit (x i)=true)).map (Function.Embedding.subtype _)

theorem mem_flags {D : Finset E} (x : Q→Mark) (bit : Mark→Bool) (i : Q) :
    i.val∈flags D x bit ↔ i.val∈D ∧ bit (x i)=true := by simp [flags,observed]

def pinned (H : Finset E) (y x : Q→Mark) := ∀i : Q,i.val∈H → x i=y i

private theorem bit_atoms (c a m l : ℝ) (b d : Bool) :
    ∑ z∈univ.filter (fun z : Mark=>z.1=b ∧ z.2.1=d),markMass c a m l z=bitMass c b*bitMass a d := by
  rw [sum_filter]
  cases b <;> cases d <;> (simp [Fintype.sum_prod_type,band_sum,markMass,bitMass];try ring)

private theorem prod_bits (D C : Finset E) (dq : D⊆Q) (cs : C⊆D) (p : ℝ) :
    (∏ i∈observed Q D,bitMass p (decide (i.val∈C)))=Bernoulli.weight D C p := by
  have map (B : Finset E) (bq : B⊆Q) : (observed Q B).map (Function.Embedding.subtype _)=B := by
    ext x;simp [observed];exact fun hb=>bq hb
  have count (B : Finset E) (bq : B⊆Q) : (observed Q B).card=B.card :=
    (card_map _).symm.trans (congrArg Finset.card (map B bq))
  have yes : (observed Q D).filter (fun i=>i.val∈C)=observed Q C := by ext i;simp [observed,and_iff_right_of_imp (fun h=>cs h)]
  have no : (observed Q D).filter (fun i=>i.val∉C)=observed Q (D\C) := by ext i;simp [observed]
  simp only [bitMass,decide_eq_true_eq,prod_ite,prod_const,yes,no,count C (cs.trans dq),count (D\C) (sdiff_subset.trans dq),Bernoulli.weight]

theorem flags_eq (D : Finset E) (dq : D⊆Q) (x : Q→Mark) (bit : Mark→Bool) (M : Finset E) (sm : M⊆D) :
    flags D x bit=M ↔ ∀i : Q,i.val∈D → bit (x i)=decide (i.val∈M) := by
  constructor
  · intro eq i h
    have v := mem_flags (D:=D) x bit i
    rw [eq] at v
    cases hi : bit (x i) <;> by_cases j : i.val∈M <;> simp_all
  · intro every;ext g
    by_cases gq : g∈Q
    · let i : Q := ⟨g,gq⟩
      change i.val∈flags D x bit ↔ i.val∈M
      rw [mem_flags]
      by_cases gd : i.val∈D
      · simp [gd,every i gd]
      · simp [gd,show i.val∉M from fun gm=>gd (sm gm)]
    · have gm : g∉M := fun m=>gq (dq (sm m))
      simp [gm,flags,gq]

theorem history_point (H C A : Finset E) (cs : C⊆Q\H) (asub : A⊆Q\H) (y : Q→Mark)
    {c a m l : ℝ} (cp : 0≤c) (cu : c≤1) (ap : 0≤a) (au : a≤1) (room : c+a-c*a≤m) (late : m≤l) (lu : l≤1) :
    let law : Law (fun _ : Q=>Mark) := ⟨fun _=>markMass c a m l,fun _=>mark_nonneg cp cu ap au room late lu,fun _=>mark_total ..⟩
    prob law (fun x=>pinned H y x ∧ flags (Q\H) x Prod.fst=C ∧ flags (Q\H) x (fun z=>z.2.1)=A)=
      (∏i∈observed Q H,markMass c a m l (y i))*Bernoulli.weight (Q\H) C c*Bernoulli.weight (Q\H) A a := by
  intro law
  let D := Q\H
  let allow (i : Q) := if i.val∈H then {y i} else univ.filter (fun z : Mark=>z.1=decide (i.val∈C) ∧ z.2.1=decide (i.val∈A))
  have ev : (fun x=>pinned H y x ∧ flags D x Prod.fst=C ∧ flags D x (fun z=>z.2.1)=A)=cylinder univ allow := by
    funext x;apply propext;rw [flags_eq D sdiff_subset x _ C cs,flags_eq D sdiff_subset x _ A asub]
    constructor
    · rintro ⟨locked,bits,aux⟩ i _
      by_cases seen : i.val∈H
      · simp [allow,seen,locked i seen]
      · have inside : i.val∈D := mem_sdiff.mpr ⟨i.prop,seen⟩
        simp [allow,seen,bits i inside,aux i inside]
    · intro hx
      have checked (i : Q) := hx i (mem_univ i)
      refine ⟨fun i seen=>?_,fun i inside=>?_,fun i inside=>?_⟩
      · simpa [allow,seen] using checked i
      · exact (show _ ∧ _ from by simpa [allow,(mem_sdiff.mp inside).2] using checked i).1
      · exact (show _ ∧ _ from by simpa [allow,(mem_sdiff.mp inside).2] using checked i).2
  change prob law (fun x=>pinned H y x ∧ flags D x Prod.fst=C ∧ flags D x (fun z=>z.2.1)=A)=_
  rw [ev,prob_cylinder,cylinderMass]
  have separate : Disjoint (observed Q H) (observed Q D) := disjoint_left.mpr (fun i hi di=>
    (mem_sdiff.mp (mem_filter.mp di).2).2 (mem_filter.mp hi).2)
  have cover : observed Q H∪observed Q D=univ := by ext i;simp [observed,D,Classical.em]
  rw [←cover,prod_union separate]
  have lhs : (∏ i∈observed Q H,∑v∈allow i,law.p i v)=∏i∈observed Q H,markMass c a m l (y i) := by
    apply prod_congr rfl;intro i hi;simp [allow,(mem_filter.mp hi).2,law]
  rw [lhs]
  have rhs : (∏ i∈observed Q D,∑v∈allow i,law.p i v)=
      (∏i∈observed Q D,bitMass c (decide (i.val∈C)))*(∏i∈observed Q D,bitMass a (decide (i.val∈A))) := by
    rw [←prod_mul_distrib];apply prod_congr rfl;intro i hi
    simpa only [allow,ite_eq_right (mem_sdiff.mp (mem_filter.mp hi).2).2,law] using bit_atoms c a m l (decide (i.val∈C)) (decide (i.val∈A))
  rw [rhs,prod_bits D C sdiff_subset cs,prod_bits D A sdiff_subset asub,mul_assoc]

end DesignThresholds.Process.Arrival
