module

public import DesignThresholds.BulkBalls

@[expose] public section

/-! Sum failure probabilities over realized histories, paying a uniform
conditional error only once. -/
noncomputable section
namespace DesignThresholds.Process.Arrival
open Finset Bulk.Product
open scoped Classical
variable {E I : Type} [Fintype E] [DecidableEq E] {Ω : E→Type} [∀i,Fintype (Ω i)]

private theorem partition_prob (L : Law Ω) (tag : (∀i,Ω i)→I) (A : (∀i,Ω i)→Prop) :
    (∑i∈univ.image tag,prob L (fun x=>tag x=i ∧ A x))=prob L A := by
  unfold prob
  rw [sum_comm];apply sum_congr rfl;intro x _
  rw [sum_eq_single (tag x)]
  · simp
  · intro i _ ne;simp [Ne.symm ne]
  · simp

theorem sum_histories (L : Law Ω) (tag : (∀i,Ω i)→I) (abort good : (∀i,Ω i)→Prop) {δ : ℝ} (dn : 0≤δ)
    (paid : ∀ y : I,(∃x,tag x=y ∧ ¬abort x) →
      prob L (fun x=>tag x=y ∧ ¬abort x ∧ ¬good x) ≤ prob L (fun x=>tag x=y)*δ) :
    1-prob L abort-δ≤prob L good := by
  have total : (∑x : ∀i,Ω i,∏i,L.p i (x i))=1 := by rw [←Fintype.prod_sum];simp [L.total]
  have compl : prob L (fun x=>¬good x)=1-prob L good := by
    apply eq_sub_of_add_eq;unfold prob;rw [←sum_add_distrib,←total];apply sum_congr rfl
    intro x _;by_cases h : good x <;> simp [h]
  have byTag (y : I) : prob L (fun x=>tag x=y ∧ ¬abort x ∧ ¬good x) ≤ prob L (fun x=>tag x=y)*δ := by
    by_cases h : ∃ x,tag x=y ∧ ¬abort x
    · exact paid y h
    · have empty : ∀x,¬(tag x=y ∧ ¬abort x ∧ ¬good x) := fun x bad=>h ⟨x,bad.1,bad.2.1⟩
      have nn : 0≤prob L (fun x=>tag x=y) := sum_nonneg (fun x _=>by split_ifs <;> first | exact le_rfl | exact prod_nonneg (fun _ _=>L.nonneg ..))
      simpa [prob,empty] using mul_nonneg nn dn
  have sum := sum_le_sum (s:=univ.image tag) (fun y _=>byTag y)
  rw [partition_prob,←sum_mul] at sum
  have all := partition_prob L tag (fun _=>True)
  simp only [and_true] at all
  have yes : prob L (fun _=>True)=1 := by simpa only [prob,if_true] using total
  rw [all,yes,one_mul] at sum
  have split := prob_le_add L abort (fun x=>¬abort x ∧ ¬good x) (fun x=>¬good x)
    (fun x h=>by by_cases skip : abort x;exact Or.inl skip;exact Or.inr ⟨skip,h⟩)
  rw [compl] at split
  linarith only [sum,split]

end DesignThresholds.Process.Arrival
