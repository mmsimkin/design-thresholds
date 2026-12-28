module

public import DesignThresholds.DependentPhysicalSource
public import DesignThresholds.BulkOrdinaryHost
public import DesignThresholds.PartiteBulkHost

@[expose] public section

/-! Counts of blocked rows in the actual ordinary and transversal stars.
For ordinary designs the factorial is retained when comparing usable and
ambient block counts. -/
noncomputable section
namespace DesignThresholds.Dependent
open Finset Bulk
open scoped Classical
variable {V : Type*} [DecidableEq V] {q r : ℕ} (Q Z : Finset (Finset V))

def slots (D : Finset (Finset V)) (f : Finset V) := D∩star Q f
def physicalRow : ↥(Q\Z) ↪ Finset V := Function.Embedding.subtype _

theorem slot_degree (D P : Finset (Finset V)) (inside : D⊆Q) (f : Finset V) :
    (P∩slots Q D f).card=degree (P∩D) f := by
  unfold slots degree
  congr 1
  ext t
  simp only [star,mem_inter,mem_filter]
  grind

theorem usable_inside (eligible : ↥(Q\Z)→Prop) (f : Finset V) :
    usable (physicalRow Q Z) (fun i=>i.val.powersetCard r) eligible f⊆star Q f := by
  intro b hb
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hb
  exact mem_filter.mpr ⟨(mem_sdiff.mp i.prop).1,(mem_powersetCard.mp (mem_filter.mp hi).2.2).1⟩

theorem slot_correct (D : Finset (Finset V)) (f : Finset V) (rank : f.card=r) (i : ↥(Q\Z))
    (hf : physicalRow Q Z i∈slots Q D f) : f∈i.val.powersetCard r :=
  mem_powersetCard.mpr ⟨(mem_filter.mp (mem_inter.mp hf).2).2,rank⟩

theorem missing_from_density (D : Finset (Finset V)) (eligible : ↥(Q\Z)→Prop) (f : Finset V) {N ε c : ℝ}
    (en : 0≤ε) (np : 0≤N) (cp : 1≤c)
    (upper : ((star Q f).card:ℝ)≤N/c)
    (lower : (1-ε)*N/c≤((univ.filter fun i : ↥(Q\Z)=>eligible i ∧ f∈i.val.powersetCard r).card:ℝ)) :
    ((slots Q D f\usable (physicalRow Q Z) (fun i=>i.val.powersetCard r) eligible f).card:ℝ)≤ε*N := by
  let A := usable (physicalRow Q Z) (fun i=>i.val.powersetCard r) eligible f
  let S := star Q f
  have sub : A⊆S := usable_inside Q Z eligible f
  have cap : (slots Q D f\A).card≤(S\A).card := card_le_card (sdiff_subset_sdiff (inter_subset_right (s₁:=D)) Subset.rfl)
  have eq := card_sdiff_add_card_eq_card sub
  have count : (A.card:ℝ)=((univ.filter fun i : ↥(Q\Z)=>eligible i ∧ f∈i.val.powersetCard r).card:ℝ) := by simp [A,usable]
  have pos := zero_lt_one.trans_le cp
  have eq' := congrArg (fun v : ℕ=>(v:ℝ)) eq
  push_cast at eq'
  apply (Nat.cast_le (α:=ℝ).mpr cap).trans
  calc ((S\A).card:ℝ) ≤ ε*N/c := by rw [←count] at lower;linarith only [eq',upper,lower,show (1-ε)*N/c=N/c-ε*N/c by ring]
       _ ≤ _ := div_le_self (mul_nonneg en np) cp

theorem ordinary_star_sharp {n q r : ℕ} (rq : r≤q) {f : Finset (Fin n)} (rank : f∈ordinary n r) :
    ((star (ordinary n q) f).card:ℝ)≤(n:ℝ)^(q-r)/(q-r).factorial := by
  rw [card_ordinary_star f ((mem_ordinary.mp rank).le.trans rq),mem_ordinary.mp rank]
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast (show (n-r).choose (q-r)*(q-r).factorial≤n^(q-r) by
    rw [Nat.mul_comm,←Nat.descFactorial_eq_factorial_mul_choose]
    exact (Nat.descFactorial_le_pow ..).trans (Nat.pow_le_pow_left (Nat.sub_le n r) _))

end DesignThresholds.Dependent
