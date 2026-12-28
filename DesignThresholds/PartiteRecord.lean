module

public import DesignThresholds.PartiteSparse
public import DesignThresholds.PartiteFilling

@[expose] public section

/-! The partite signed successor at one abstract site. The finite named
pattern precedes private-label placement and includes every supported row
that can survive cancellation. -/
noncomputable section
namespace DesignThresholds.PartiteLift
open Finset Replacement
open scoped Classical
variable {q n : ℕ}

theorem support_card_le_mass {T : Type*} (F : T→₀ℤ) : (F.support.card:ℤ)≤ mass F := by
  unfold mass Finsupp.sum
  calc
    _ = ∑ _t∈F.support,(1:ℤ) := by simp
    _ ≤ _ := by
      apply sum_le_sum
      intro t ht
      have nz := Finsupp.mem_support_iff.mp ht
      change 1≤|F t|
      exact (Int.add_one_le_iff.mpr (abs_pos.mpr nz))

private theorem sum_mass {T I : Type*} [DecidableEq I] (s : Finset I) (g : I→(T→₀ℤ)) :
    mass (∑i∈s,g i)≤ ∑i∈s,mass (g i) := by
  induction s using Finset.induction_on with
  | empty => simp [mass]
  | insert i s out ih => simpa only [sum_insert out] using
      (mass_add (g i) (∑j∈s,g j)).trans (add_le_add le_rfl ih)

private theorem sign_mass {T : Type*} (F : T→₀ℤ) (j : ℕ) : mass (((-1:ℤ)^j) • F)=mass F := by
  rw [mass_on _ (Finsupp.support_smul : (((-1:ℤ)^j) • F).support⊆F.support)]
  unfold mass Finsupp.sum
  apply sum_congr rfl
  intro t _
  simp [abs_mul,abs_pow]

theorem lift_mass {K V : Type*} [DecidableEq K] [DecidableEq V] (A : Finset K) (z : K→V)
    (B : Finset K→SignedRows K V) (M : ℕ) (cap : ∀I⊆A,I≠A → mass (B I)≤M) :
    mass (lift A z B)≤2^A.card*(M:ℤ) := by
  apply (sum_mass A.powerset (term A z B)).trans
  calc
    _ ≤ ∑ _I∈A.powerset,(M:ℤ) := by
      apply sum_le_sum
      intro I hi
      by_cases eq : I=A
      · simp [term,eq,mass]
      · rw [term,ite_eq_right eq,sign_mass]
        exact (mass_push _ _).trans (cap I (mem_powerset.mp hi) eq)
    _ = _ := by simp

abbrev Data (q n : ℕ) := Finset (Fin q)→SignedRows (Fin q) (Fin n)

def successorPattern (A : Finset (Fin q)) (B : Data q n) : Finset (NamedSet (Fin q) (Fin q×Fin n)) :=
  (A.powerset.erase A).biUnion (fun I=>(B I).support.image fun t=>(t,A\I))

theorem successorPattern_bound (A : Finset (Fin q)) (B : Data q n) (M : ℕ) (cap : ∀I⊆A,I≠A → mass (B I)≤M) :
    (successorPattern A B).card≤2^A.card*M := by
  apply (card_biUnion_le_card_mul _ _ M _).trans
  · exact Nat.mul_le_mul_right M ((card_le_card (erase_subset ..)).trans_eq (card_powerset _))
  · intro I hI
    apply card_image_le.trans
    exact_mod_cast (support_card_le_mass _).trans (cap I (mem_powerset.mp (mem_erase.mp hI).2) (mem_erase.mp hI).1)

theorem successorPattern_row (A : Finset (Fin q)) (B : Data q n) (ok : Compatible A B)
    (typed : ∀I⊆A,I≠A → ∀u∈(B I).support,Typed I u)
    {t} (ht : t∈successorPattern A B) :
    arity t=A.card ∧ t.2.Nonempty ∧
      (∀i∈t.2,∀v∈t.1,v.1≠i) ∧
      (∃ i∈A, ∃ u∈(B (A.erase i)).support,t.1⊆u) := by
  obtain ⟨I,hI,hrow⟩ := mem_biUnion.mp ht
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hrow
  obtain ⟨ne,sub⟩ := mem_erase.mp hI
  have inc := mem_powerset.mp sub
  have tr := typed I inc ne u hu
  obtain ⟨i,hi,notI⟩ := not_subset.mp (fun rev=>ne (Subset.antisymm inc rev))
  have erased : I⊆A.erase i := subset_erase.mpr ⟨inc,notI⟩
  have eq := ok (A.erase i) (erase_subset ..) (fun eq=>notMem_erase i A (eq.symm ▸ hi)) I erased
  have support : u∈(marginal I (B (A.erase i))).support := eq ▸ hu
  obtain ⟨v,hv,eqv⟩ := mem_image.mp (Finsupp.mapDomain_support support)
  refine ⟨?_,⟨i,mem_sdiff.mpr ⟨hi,notI⟩⟩,?_,i,hi,v,hv,eqv ▸ filter_subset ..⟩
  · have k := (card_image_of_injOn tr.2).symm.trans (congrArg card tr.1)
    simp only [arity,card_sdiff_of_subset inc,k]
    exact Nat.add_sub_of_le (card_le_card inc)
  · intro a ha v hv same
    exact (mem_sdiff.mp ha).2 (same ▸ tr.1 ▸ mem_image_of_mem Prod.fst hv)

theorem successorPattern_realizes (A : Finset (Fin q)) (B : Data q n)
    (typed : ∀I⊆A,I≠A → ∀u∈(B I).support,Typed I u)
    (z : Fin q→Fin n) {t} (ht : t∈(lift A z B).support) :
    ∃u∈successorPattern A B,realize (fun i=>(i,z i)) u=t := by
  obtain ⟨I,sub,ne,e,he,rfl⟩ := lift_support ht
  refine ⟨(e,A\I),mem_biUnion.mpr ⟨I,mem_erase.mpr ⟨ne,mem_powerset.mpr sub⟩,mem_image_of_mem _ he⟩,?_⟩
  have fix : restrict I e=e := filter_true_of_mem (fun v hv=>(typed I sub ne e he).1 ▸ mem_image_of_mem Prod.fst hv)
  simp [realize,pad,fix]

end DesignThresholds.PartiteLift
