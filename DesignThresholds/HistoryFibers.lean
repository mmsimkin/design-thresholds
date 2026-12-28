module

public import DesignThresholds.PatternConcentration
public import DesignThresholds.DependentExposure

@[expose] public section

/-! A revelation of Bernoulli coordinates specifies the ones and zeros on the
whole tested set. Its unnormalized mass factors even for zero-probability values. -/
noncomputable section
namespace DesignThresholds.Process.Arrival
open Finset Bernoulli
open scoped Classical
variable {E : Type} [DecidableEq E]

theorem fixed_history {Q R V : Finset E} (rq : R⊆Q) (vr : V⊆R) (p : ℝ) (A : Finset E→Prop) :
    prob Q p (fun H=>H∩R=V ∧ A H)=weight R V p * prob (Q\R) p (fun K=>A (V∪K)) := by
  rw [←expect_indicator]
  conv_lhs => rw [←union_sdiff_of_subset rq,expect_union _ _ disjoint_sdiff]
  calc
    _ = Bernoulli.expect R p (fun H=>if H=V then prob (Q\R) p (fun K=>A (V∪K)) else 0) := by
      apply Bernoulli.expect_congr
      intro H hH
      have inter (K : Finset E) (hk : K⊆Q\R) : (H∪K)∩R=H := by
        ext e
        constructor
        · intro he;obtain ⟨m,old⟩ := mem_inter.mp he
          exact (mem_union.mp m).resolve_right (fun h=> (mem_sdiff.mp (hk h)).2 old)
        · intro he;exact mem_inter.mpr ⟨mem_union_left _ he,hH he⟩
      by_cases hv : H=V
      · subst H;rw [ite_eq_left rfl,←expect_indicator]
        apply Bernoulli.expect_congr;intro K hk;simp [inter K hk]
      · rw [ite_eq_right hv]
        apply (Bernoulli.expect_congr (Y:=fun _=>0) p _).trans (expect_const ..)
        intro K hk;simp [inter K hk,hv]
    _ = _ := by simp [Bernoulli.expect,mul_ite,vr]

theorem independent_inclusion {Q W : Finset E} (sub : W⊆Q) (p : ℝ) (B : Finset E→Prop)
    (skip : ∀V⊆W,∀K⊆Q\W,B (V∪K)↔B K) :
    prob Q p (fun H => W⊆H ∧ B H)=p^W.card*prob Q p B := by
  have base : prob Q p B=prob (Q\W) p B := by
    rw [←expect_indicator]
    conv_lhs => rw [←union_sdiff_of_subset sub,expect_union _ _ disjoint_sdiff]
    apply (Bernoulli.expect_congr (Y:=fun _=>prob (Q\W) p B) p (fun V hv=>by
      rw [←expect_indicator]
      apply Bernoulli.expect_congr;intro K hk;simp [skip V hv K hk])).trans
    exact expect_const .. 
  have pinned := fixed_history sub (Subset.rfl : W⊆W) p B
  have eq : (fun H : Finset E => H∩W=W ∧ B H)=(fun H=>W⊆H ∧ B H) := by
    funext H;apply propext;simp [inter_eq_right]
  have unchanged : prob (Q\W) p (fun K=>B (W∪K))=prob (Q\W) p B := by
    rw [←expect_indicator,←expect_indicator];apply Bernoulli.expect_congr;intro K hk;simp [skip W Subset.rfl K hk]
  simpa [eq,weight,unchanged,base] using pinned

end DesignThresholds.Process.Arrival
