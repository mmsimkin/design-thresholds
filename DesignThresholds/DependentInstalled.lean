module

public import DesignThresholds.InstalledComparison
public import DesignThresholds.DependentTrial

@[expose] public section

/-! Compare the independent installation, pivot and bulk samples with one
physical auxiliary sample, keeping the weighted main family intact. -/
noncomputable section
namespace DesignThresholds.Dependent
open Finset Bernoulli Precover ArmLists
open scoped Classical

theorem installed_failure {Ω I R X S B : Type*} [DecidableEq I] [DecidableEq R] [DecidableEq B]
    (blocks : Finset B) (event prepared : Finset B→Prop)
    (mono : ∀H K,H⊆K → event H → event K)
    (J : Installation I B X S) (roles : Finset (R×B)) (ids : Finset R)
    (bd : B→Finset I) (M L d : ℕ) {pRole pArm pPre pBulk p e₁ e₂ : ℝ}
    (pr : 0≤pRole ∧ pRole≤1) (pa : 0≤pArm ∧ pArm≤1) (pp : 0≤pPre ∧ pPre≤1)
    (pb : 0≤pBulk ∧ pBulk≤1) (top : p≤1)
    (roleIn : ∀i∈roles,i.1∈ids ∧ i.2∈blocks)
    (armIn : ∀i∈J.host,i.1∈bd i.2 ∧ i.2∈blocks) (width : ∀t∈blocks,(bd t).card≤d)
    (budget : pPre+ids.card*pRole+d*M*L*pArm+pBulk≤p)
    (prep : expect roles pRole (fun H=>prob (J.unread M L (fun _=>0)) pArm
      (fun F=>¬prepared (allInstalled H F)))≤e₁)
    (w : Ω→ℝ) (U : Finset Ω) (P : Ω→Finset B) (nn : ∀x∈U,0≤w x) (eb : 0≤e₂)
    (finish : ∀layers,prepared layers →
      (∑x∈U,w x*expect blocks pPre (fun K=>prob blocks pBulk (fun A=>¬event (P x∪K∪A∪layers))))≤ mass w U*e₂) :
    (∑x∈U,w x*prob blocks p (fun A=>¬event (P x∪A)))≤ mass w U*(e₁+e₂) := by
  let arms := J.unread M L (fun _=>0)
  let primary (x : Ω) (layers : Finset B) :=
    expect blocks pPre (fun K=>prob blocks pBulk (fun A=>¬event (P x∪K∪A∪layers)))
  have source (x : Ω) :
      prob blocks p (fun A=>¬event (P x∪A)) ≤
        expect roles pRole (fun H=>expect arms pArm (fun F=>primary x (allInstalled H F))) := by
    have cmp := J.physical_comparison roles ids blocks bd M L d pr pa pp pb top roleIn armIn width budget
      (fun A=>event (P x∪A)) (fun H K sub=>mono _ _ (union_subset_union_right sub))
    unfold VariableBernoulli.prob at cmp
    rw [J.independent_sources] at cmp
    have inner (H : Finset (R×B)) (F : Finset (Bit I B)) (K : Finset B) :
        expect blocks pBulk (fun A=> if event (P x∪(((H.disjSum F).disjSum (K.disjSum A)).image Installation.allPhysical)) then 1 else 0) =
          1-prob blocks pBulk (fun A=>¬event (P x∪K∪A∪allInstalled H F)) := by
      simp only [image_all,union_assoc]
      rw [expect_indicator,prob_not];ring
    simp_rw [inner,expect_sub,Bernoulli.expect_const] at cmp
    rw [prob_not]
    change 1-expect roles pRole (fun H=>expect arms pArm (fun F=>primary x (allInstalled H F)))≤_ at cmp
    linarith only [cmp]
  have combined (layers : Finset B) :
      (∑x∈U,w x*primary x layers)≤ mass w U*(if ¬prepared layers then 1 else 0)+mass w U*e₂ := by
    by_cases yes : prepared layers
    · simpa only [not_not_intro yes,if_false,mul_zero,zero_add] using finish layers yes
    · rw [ite_eq_left yes,mul_one]
      apply le_trans _ (le_add_of_nonneg_right (mul_nonneg (mass_nonneg nn) eb))
      unfold mass
      apply sum_le_sum;intro x hx
      apply mul_le_of_le_one_right (nn x hx)
      apply le_trans (expect_mono _ pp.1 pp.2 (Y:=fun _=>1) _)
      · rw [Bernoulli.expect_const]
      intro K _
      exact (prob_mono_event pb.1 pb.2 (B:=fun _=>True) (fun _ _ _=>trivial)).trans_eq (prob_true ..)
  have integrate := expect_mono roles pr.1 pr.2 (fun H _=>expect_mono arms pa.1 pa.2 (fun F _=>combined (allInstalled H F)))
  simp only [expect_sum,expect_const_mul,expect_add,Bernoulli.expect_const,expect_indicator] at integrate
  apply (sum_le_sum (s:=U) (fun x hx=>mul_le_mul_of_nonneg_left (source x) (nn x hx))).trans
  apply integrate.trans
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left prep (mass_nonneg nn)) le_rfl

end DesignThresholds.Dependent
