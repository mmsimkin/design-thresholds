module

public import DesignThresholds.PartiteRecord

@[expose] public section

/-! Part-preserving placement of one lower-rank signed successor. Its
inclusion and marginal identities hold after the private labels are chosen. -/
noncomputable section
namespace DesignThresholds.PartiteLift
open Finset Replacement
open scoped Classical
variable {q n k r : ℕ}

def previousLabels (A : Finset (Fin q)) (B : Data q n) := (successorPattern A B).biUnion Prod.fst

theorem previousLabels_bound (A : Finset (Fin q)) (B : Data q n) (M : ℕ)
    (ok : Compatible A B) (shape : ∀I⊆A,I≠A → ∀u∈(B I).support,Typed I u) (cap : ∀I⊆A,I≠A → mass (B I)≤M) :
    (previousLabels A B).card≤(2^A.card*M)*A.card := by
  apply (card_biUnion_le_card_mul _ _ A.card _).trans (Nat.mul_le_mul_right _ (successorPattern_bound A B M cap))
  intro t ht
  have size := (successorPattern_row A B ok shape ht).1
  exact (Nat.le_add_right t.1.card t.2.card).trans_eq size

theorem place_lower_successor {E : Type*} [DecidableEq E] (A : Finset (Fin q)) (B : Data q n) (M : ℕ)
    (old : Finset (Fin q×Fin n)) (G : Set (Finset (Fin q×Fin n))) (face : E→Finset (Fin q×Fin n)) (W : Finset E)
    {labels width n₀ : ℕ} {L : ℕ→ℝ} {C a δ δ₀ ε₀ : ℝ}
    (cal : PlacementCalibration k ((2^k*M)*2^k) labels width C a L δ₀ ε₀ n₀)
    (kA : A.card=k) (kr : k<r) (rq : r<q) (hn : n₀≤n) (small : δ≤δ₀) (nonneg : 0≤a)
    (covers : previousLabels A B⊆old) (space : old.card+q≤labels)
    (ok : Compatible A B) (typed : ∀I⊆A,I≠A → ∀u∈(B I).support,Typed I u)
    (cap : ∀I⊆A,I≠A → mass (B I)≤M)
    (live : ∀I⊆A,I≠A → ∀u∈(B I).support,∀ v⊆u,v∈G)
    (legal : ∀ T∈G,T∈partite q n T.card)
    (missing : ∀ T∈G,T.card+1<r → ∀ i:Fin q,i∉T.image Prod.fst →
      ((Robust.missing G (partite q n) T (Bulk.Partite.part n i)).card:ℝ)≤δ*n)
    (sizes : ∀e∈W,(face e).card=k) (load : ∀T : Finset (Fin q×Fin n),T.card≤k →
      ((through face W T).card:ℝ)≤L T.card*(n:ℝ)^(k-T.card)) :
    ∃ z : Fin q→Fin n,
      (∀i,(i,z i)∉old) ∧ (∀I⊆A,I≠A → marginal I (lift A z B)=B I) ∧
      (∀ j<k,inclusion j (lift A z B)=∑ I∈A.powersetCard j,B I) ∧ mass (lift A z B)≤2^k*(M:ℤ) ∧
      ∀ t∈(lift A z B).support,Typed A t ∧ t∈G ∧
        (∃i∈A,(i,z i)∈t ∧ ∃u∈(B (A.erase i)).support,t∩old⊆u) ∧
        ∀T⊆t,¬T⊆t∩old → ((through face W T).card:ℝ)<L T.card*(n:ℝ)^(k-T.card)/2 := by
  let F := successorPattern A B
  have oldSub (b) (hb:b∈F) : b.1⊆old := (subset_biUnion_of_mem Prod.fst hb).trans covers
  have row (b) (hb:b∈F) := successorPattern_row A B ok typed hb
  have compat : Replacement.Compatible univ (fun i=>labelClass n i) F := compatible_parts _ _
    (fun t ht=>(row t ht).2.2.1) (fun _ _=>Function.injective_id.injOn)
  obtain ⟨σ,parts,_,new,_,pass⟩ := place_bounded (g:=k) (η:=1) (ε:=1) F old univ
    (fun i=>labelClass n i) face W ∅ (·∈G) cal (by omega) le_rfl hn (by norm_num) small nonneg (by simpa using space)
    (Nat.mul_le_mul_right _ (by simpa only [F,kA] using successorPattern_bound A B M cap))
    (fun _=>card_labelClass ..) (fun _=>subset_univ _) sizes (fun C _ sz=>by simpa only [mul_one] using load C sz)
    (fun i T _ sz hT free=>PartiteAbsorber.missing_bound (by omega) (cal.large n hn).1 G legal missing i T (by omega) hT free)
    (fun impossible=>(Nat.lt_irrefl _ impossible).elim) (subset_univ _) oldSub (fun t ht=>(row t ht).1.trans kA)
    (fun t ht=>(Nat.le_add_right _ _).trans_eq ((row t ht).1.trans kA)) (fun t ht v sub=>by
      obtain ⟨i,hi,u,hu,inc⟩ := (row t ht).2.2.2
      exact live _ (erase_subset ..) (fun eq=>notMem_erase i A (eq.symm ▸ hi)) u hu v (sub.trans inc)) compat
  let z (i : Fin q) := (σ i).2
  have sigma : (fun i=>(i,z i))=σ := funext (fun i=>Prod.ext (mem_labelClass.mp (parts i)).symm rfl)
  have safe : ∀i,(i,z i)∉old := by simpa only [←sigma] using new
  refine ⟨z,safe,(fun I sub ne=>lift_marginal z ok sub ne),(fun j small=>lift_inclusion z ok typed j (kA ▸ small)),
    (by simpa only [kA] using lift_mass A z B M cap),?_⟩
  intro t ht
  obtain ⟨b,hb,equals⟩ := successorPattern_realizes A B typed z ht
  rw [sigma] at equals
  have size : t.card=k := by
    have typedRow := typed_lift typed ht
    exact (card_image_of_injOn typedRow.2).symm.trans ((congrArg card typedRow.1).trans kA)
  have all := pass b hb
  rw [equals] at all
  refine ⟨typed_lift typed ht,((all t Subset.rfl).1 size.le).1,lift_old_support ok old (fun i _=>safe i) ht,?_⟩
  intro T sub var
  have notOld : ¬T⊆b.1 := fun inc=>var (subset_inter sub (inc.trans (oldSub b hb)))
  have estimate := ((all T sub).1 ((card_le_card sub).trans_eq size)).2 notOld
  simpa only [mul_one] using estimate

end DesignThresholds.PartiteLift
