module

public import DesignThresholds.PartiteCopySite

@[expose] public section

/-! A complete transversal abstract block induces a balanced physical piece.
Its choices of signed rows need agree only on their actual lower marginals. -/
noncomputable section
namespace DesignThresholds.PartiteLift
open Finset Template.Copies
open scoped Classical
variable {q r n : ℕ}

private theorem project_row (z : SignedRows (Fin q) (Fin n)) (A : Finset (Fin q)) {u : Physical q n} {j}
    (rank : u∈partite q n j) (typed : ∀e∈z.support,Typed A e) (sub : u.image Prod.fst⊆A) :
    projectZ A u z=(marginal (u.image Prod.fst) z) u := by
  let pool := star ((partite q n A.card).filter (fun e=>e.image Prod.fst=A)) u
  let live := z.support.filter (u⊆·)
  have inc : live⊆pool := by
    intro e he
    obtain ⟨hs,within⟩ := mem_filter.mp he
    have shape := typed e hs
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_partite.mpr ⟨typed_card shape,congrArg card shape.1⟩,shape.1⟩,within⟩
  change (∑ e∈pool,z e)=_
  rw [←sum_subset inc (fun e he off=>Finsupp.notMem_support_iff.mp (fun nz=>off (mem_filter.mpr ⟨nz,(mem_filter.mp he).2⟩)))]
  simp only [live,sum_filter,marginal,Finsupp.mapDomain,Finsupp.sum,_root_.sum_apply,Finsupp.single_apply]
  exact sum_congr rfl fun e he=>by
    simp only [eq_comm (a := u) (b := restrict (u.image Prod.fst) e),
      restricted_eq sub (typed e he) (physical_typed rank)]

private theorem project_other (z : SignedRows (Fin q) (Fin n)) {A B : Finset (Fin q)} (ne : A≠B) (u : Physical q n)
    (typed : ∀e∈z.support,Typed A e) : projectZ B u z=0 := by
  apply sum_eq_zero
  intro e he
  exact Finsupp.notMem_support_iff.mp (fun nz=>ne ((typed e nz).1.symm.trans (mem_filter.mp (mem_filter.mp he).1).2))

theorem candidate_signed (Q : Physical q n) (qRank : Q∈partite q n q) (P z : RecordMap q n)
    (typed : ∀S∈Q.powersetCard r,∀b∈(z S).support,Typed (S.image Prod.fst) b)
    (proj : ∀S∈Q.powersetCard r,∀I⊆S.image Prod.fst,I.card<r → marginal I (z S)=P (restrict I S)) :
    (∑S∈Q.powersetCard r,(z S : Physical q n→ℤ))∈balancedGroup q r n := by
  have full : Q.image Prod.fst=univ := eq_univ_of_card _ (by simpa using (mem_partite.mp qRank).2)
  intro j small u ur A hA B hB sub inc
  have each (I) (rank : I∈ordinary q r) (inside : u.image Prod.fst⊆I) :
      projectZ I u (∑S∈Q.powersetCard r,(z S : Physical q n→ℤ))=(P (restrict (u.image Prod.fst) Q)) u := by
    let T := restrict I Q
    have contains : I⊆Q.image Prod.fst := full.symm ▸ subset_univ _
    have shape := typed_restrict contains (physical_typed qRank)
    have inQ : T∈Q.powersetCard r := mem_powersetCard.mpr ⟨filter_subset ..,(typed_card shape).trans (mem_ordinary.mp rank)⟩
    have type : T.image Prod.fst=I := shape.1
    rw [map_sum,Finset.sum_eq_single T]
    · rw [←type,project_row (z T) _ ur (typed T inQ) (type.symm ▸ inside),
        proj T inQ _ (type.symm ▸ inside) ((mem_partite.mp ur).2.trans_lt small)]
      have eq : restrict (u.image Prod.fst) T=restrict (u.image Prod.fst) Q := by
        ext x
        simp only [T,restrict,mem_filter]
        exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,inside h.2⟩,h.2⟩⟩
      rw [eq]
    · intro S hs different
      apply project_other (z S) _ _ (typed S hs)
      intro eq
      apply different
      apply eq_of_subset_of_card_le _ ((mem_powersetCard.mp inQ).2.le.trans (mem_powersetCard.mp hs).2.ge)
      intro x hx
      exact mem_filter.mpr ⟨(mem_powersetCard.mp hs).1 hx,eq ▸ mem_image_of_mem Prod.fst hx⟩
    · exact fun no=>(no inQ).elim
  rw [each A hA sub,each B hB inc]

theorem candidate_piece (Q : Physical q n) (rank : Q∈partite q n q) (P z : RecordMap q n) (J : CopiesMap q n)
    (typed : ∀S∈Q.powersetCard r,∀b∈(z S).support,Typed (S.image Prod.fst) b)
    (proj : ∀S∈Q.powersetCard r,∀I⊆S.image Prod.fst,I.card<r → marginal I (z S)=P (restrict I S))
    (balance : ∀S∈Q.powersetCard r,(fun e=>indicator (J S) e-z S e)∈balancedGroup q r n)
    (dis : ∀S∈Q.powersetCard r,∀T∈Q.powersetCard r,S≠T → Disjoint (J S) (J T)) :
    Robust.Balanced q r n (fun e=>if e∈(Q.powersetCard r).biUnion J then 1 else 0) := by
  have all := (balancedGroup q r n).add_mem ((balancedGroup q r n).sum_mem balance) (candidate_signed Q rank P z typed proj)
  apply (z_of_nat _).mp
  apply balanced_congr_rows all
  intro e _
  simp only [Pi.add_apply,Finset.sum_apply,←sum_add_distrib,sub_add_cancel,indicator_union _ J dis]
  simp only [indicator];split <;> rfl

end DesignThresholds.PartiteLift
