module

public import DesignThresholds.PhysicalSeparation
public import DesignThresholds.PivotSample

@[expose] public section

/-! Forgetting all but one arrival flag gives exactly the Bernoulli law
on the original physical block set. -/
noncomputable section
namespace DesignThresholds.Process
open Finset Bulk.Product
open scoped Classical

theorem sampled_atom {E : Type} [Fintype E] [DecidableEq E] {Ω : E→Type} [∀i,Fintype (Ω i)] (L : Law Ω)
    (hit : ∀i,Finset (Ω i)) {p : ℝ} (marginal : ∀i,∑o∈hit i,L.p i o=p) (H : Finset E) :
    prob L (fun x=>sampled hit x=H) = Bernoulli.weight univ H p := by
  let allow (i : E) := if i∈H then hit i else (hit i)ᶜ
  have eq : (fun x=>sampled hit x=H) = cylinder univ allow := by
    funext x;apply propext
    constructor
    · intro equal i _
      have flag : x i∈hit i ↔ i∈H := by rw [←equal];simp [sampled]
      by_cases h : i∈H <;> simp [allow,h,flag]
    · intro flags
      ext i
      have f := flags i (mem_univ _)
      by_cases h : i∈H <;> simpa [sampled,allow,h] using f
  rw [eq,prob_cylinder,cylinderMass]
  have mass (i : E) : (∑o∈allow i,L.p i o)=if i∈H then p else 1-p := by
    by_cases h : i∈H
    · simp [allow,h,marginal]
    · have sum := sum_add_sum_compl (hit i) (L.p i)
      rw [L.total,marginal] at sum
      simp [allow,h];linarith only [sum]
  simp [mass,Bernoulli.weight,prod_ite,Finset.sdiff_eq_filter]

theorem sampled_event {E : Type} [Fintype E] [DecidableEq E] {Ω : E→Type} [∀i,Fintype (Ω i)] (L : Law Ω)
    (hit : ∀i,Finset (Ω i)) {p : ℝ} (marginal : ∀i,∑o∈hit i,L.p i o=p) (event : Finset E→Prop) :
    prob L (fun x=>event (sampled hit x)) = Bernoulli.prob univ p event := by
  let atom (x : ∀i,Ω i) := ∏i,L.p i (x i)
  let cost (x : ∀i,Ω i) := if event (sampled hit x) then atom x else 0
  change (∑x,cost x)=_
  rw [←sum_fiberwise univ (sampled hit) cost]
  unfold Bernoulli.prob
  simp only [powerset_univ,sum_filter]
  apply sum_congr rfl;intro H _
  by_cases h : event H
  · rw [ite_eq_left h,←sampled_atom L hit marginal H]
    unfold prob;apply sum_congr rfl
    intro x _
    by_cases eq : sampled hit x=H <;> simp [cost,eq,h,atom]
  · rw [ite_eq_right h]
    exact sum_eq_zero (fun x hx=>by
      by_cases eq : sampled hit x=H <;> simp [cost,eq,h])

theorem physical_marginal {E : Type} [DecidableEq E] (Q : Finset E) {Ω : Q→Type} [∀i,Fintype (Ω i)]
    (L : Law Ω) (hit : ∀i,Finset (Ω i)) {p : ℝ} (marginal : ∀i,∑o∈hit i,L.p i o=p) (event : Finset E→Prop) :
    prob L (fun x=>event ((sampled hit x).map (Function.Embedding.subtype _))) = Bernoulli.prob Q p event := by
  rw [sampled_event L hit marginal (fun H=>event (H.map (Function.Embedding.subtype _))),←Bernoulli.prob_map]
  congr 1;ext e;simp

end DesignThresholds.Process
