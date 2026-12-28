module

public import DesignThresholds.PartiteRecordLevel

@[expose] public section

/-! Build the new signed record at a particular abstract site from its actual
lower-rank record family. All old dependencies come from proper subfaces. -/
noncomputable section
namespace DesignThresholds.PartiteLift
open Finset Replacement Template.Signed
open scoped Classical
variable {q n k r M : ℕ}

structure Prior (k M : ℕ) (P : RecordMap q n) (G : Set (Physical q n)) : Prop where
  shape : ∀ j≤k,∀ S∈partite q n j,∀t∈(P S).support,Typed (S.image Prod.fst) t
  project : ∀ j≤k,∀ S∈partite q n j,∀I⊆S.image Prod.fst,marginal I (P S)=P (restrict I S)
  cost : ∀ j≤k,∀S∈partite q n j,mass (P S)≤M
  live : ∀ j≤k,∀ S∈partite q n j,∀t∈(P S).support,∀v⊆t,v∈G

theorem restrict_rank {S : Physical q n} {j} (sized : S∈partite q n j) {I : Finset (Fin q)} (inside : I⊆S.image Prod.fst) :
    restrict I S∈partite q n I.card := by
  have shape := typed_restrict inside (physical_typed sized)
  exact mem_partite.mpr ⟨typed_card shape,congrArg card shape.1⟩

private theorem restrict_nested {I J : Finset (Fin q)} (sub : I⊆J) (S : Physical q n) :
    restrict I (restrict J S)=restrict I S := by
  ext x
  simp only [restrict,mem_filter]
  exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,sub h.2⟩,h.2⟩⟩

theorem Prior.at_site {P : RecordMap q n} {G : Set (Physical q n)} (low : Prior k M P G)
    (S : Physical q n) (rank : S∈partite q n (k+1)) :
    let A := S.image Prod.fst
    let B := inputs P S
    Compatible A B ∧ (∀I⊆A,I≠A → ∀u∈(B I).support,Typed I u) ∧
      (∀I⊆A,I≠A → mass (B I)≤M) ∧ (∀I⊆A,I≠A → ∀u∈(B I).support,∀ v⊆u,v∈G) := by
  intro A B
  have smaller (I) (sub:I⊆A) (ne:I≠A) : I.card≤k :=
    Nat.le_of_lt_succ ((card_lt_card (ssubset_of_subset_of_ne sub ne)).trans_eq (mem_partite.mp rank).2)
  refine ⟨?_,?_,fun I sub ne=>low.cost I.card (smaller I sub ne) _ (restrict_rank rank sub),
    fun I sub ne=>low.live I.card (smaller I sub ne) _ (restrict_rank rank sub)⟩
  · intro I sub ne J inc
    have parts := restrict_parts sub (physical_typed rank)
    exact (low.project I.card (smaller I sub ne) _ (restrict_rank rank sub) J (by rw [parts];exact inc)).trans (congrArg P (restrict_nested inc S))
  · intro I sub ne u hu
    have parts := restrict_parts sub (physical_typed rank)
    exact parts ▸ low.shape I.card (smaller I sub ne) _ (restrict_rank rank sub) u hu

theorem make_record {E : Type*} [DecidableEq E] (P : RecordMap q n) (G : Set (Physical q n))
    (S : Physical q n) (site : S∈partite q n (k+1)) (low : Prior k M P G)
    (face : E→Physical q n) (W : Finset E)
    {labels width n₀ : ℕ} {L : ℕ→ℝ} {C a δ δ₀ ε₀ : ℝ}
    (cal : PlacementCalibration (k+1) ((2^(k+1)*M)*2^(k+1)) labels width C a L δ₀ ε₀ n₀)
    (kr : k+1<r) (rq : r<q) (hn : n₀≤n) (small : δ≤δ₀) (ap : 0≤a)
    (space : (2^(k+1)*M)*(k+1)+q≤labels)
    (legal : ∀T∈G,T∈partite q n T.card)
    (missing : ∀T∈G,T.card+1<r → ∀i:Fin q,i∉T.image Prod.fst →
      ((Robust.missing G (partite q n) T (Bulk.Partite.part n i)).card:ℝ)≤δ*n)
    (sizes : ∀e∈W,(face e).card=k+1) (load : ∀T : Physical q n,T.card≤k+1 →
      ((through face W T).card:ℝ)≤L T.card*(n:ℝ)^(k+1-T.card)) :
    let O := previousLabels (S.image Prod.fst) (inputs P S)
    ∃ v : SignedRows (Fin q) (Fin n), ∃ F : Physical q n,
      LocalRecord P S G k (2^(k+1)*M) v F ∧ Disjoint O F ∧
      ∀ B∈v.support,∀T⊆B,¬T⊆O → ((through face W T).card:ℝ)<L T.card*(n:ℝ)^(k+1-T.card)/2 := by
  intro O
  let A := S.image Prod.fst
  let inputsS := inputs P S
  have aSize : A.card=k+1 := (mem_partite.mp site).2
  obtain ⟨ok,typed,cap,live⟩ := low.at_site S site
  have labelsCap : O.card+q≤labels := by
    have c := previousLabels_bound A inputsS M ok typed cap
    rw [aSize] at c
    exact (Nat.add_le_add_right c q).trans space
  obtain ⟨z,off,marg,proj,cost,points⟩ := place_lower_successor A inputsS M O G face W cal aSize kr rq hn small ap
    Subset.rfl labelsCap ok typed cap live legal missing sizes load
  let F := univ.image (fun i=>(i,z i))
  let v := lift A z inputsS
  have apart : Disjoint O F := by
    apply disjoint_left.mpr
    rintro x inO hf
    obtain ⟨i,_,rfl⟩ := mem_image.mp hf
    exact off i inO
  have td (t) (ht:t∈v.support) := (points t ht).1
  refine ⟨v,F,⟨?_,proj,by exact_mod_cast cost,td,(fun t ht=>(points t ht).2.1),?_⟩,apart,?_⟩
  · intro I sub
    by_cases eq : I=S.image Prod.fst
    · rw [ite_eq_left eq,eq]; exact marginal_self td
    · rw [ite_eq_right eq]; exact marg I sub eq
  · intro t ht
    obtain ⟨i,hi,_,u,hu,owns⟩ := (points t ht).2.2.1
    let K := A.erase i
    have cardK : K.card=k := by change (A.erase i).card=k;have sd := card_erase_add_one hi;omega
    have sub : K⊆A := erase_subset ..
    have key := restrict_rank site sub
    have proper : K≠A := fun eq=>notMem_erase i A (show i∈K by rw [eq];exact hi)
    have shape := typed K sub proper u hu
    have all : t\F⊆t∩O := by
      obtain ⟨b,hb,eq⟩ := successorPattern_realizes A inputsS typed z ht
      intro x hx
      obtain ⟨inT,out⟩ := mem_sdiff.mp hx
      refine mem_inter.mpr ⟨inT,?_⟩
      rcases mem_union.mp (eq.symm ▸ inT : x∈Replacement.realize (fun i=>(i,z i)) b) with fixed|new
      · exact mem_biUnion.mpr ⟨b,hb,fixed⟩
      · obtain ⟨j,_,rfl⟩ := mem_image.mp new
        exact (out (mem_image_of_mem _ (mem_univ _))).elim
    exact ⟨restrict K S,cardK ▸ key,filter_subset ..,u,hu,(typed_card shape).trans cardK,all.trans owns⟩
  · intro B hB T sub var
    exact (points B hB).2.2.2 T sub (fun old=>var (old.trans inter_subset_right))

end DesignThresholds.PartiteLift
