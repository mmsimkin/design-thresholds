module

public import DesignThresholds.ArrivalOrder
public import DesignThresholds.HittingSemantics
public import Mathlib.Data.Finset.Max

@[expose] public section

/-! Finite initial segments, whether ranked in the whole host or just
inside an exposed star. -/
noncomputable section
namespace DesignThresholds.Process
open Finset
open scoped Classical
variable {E : Type} [DecidableEq E]

theorem first_subset (S : Finset E) {lam : ℕ} (enough : lam≤S.card) (rank : E→ℕ)
    (inj : Set.InjOn rank (S:Set E)) :
    ∃ T⊆S,T.card=lam ∧ ∀a∈T,∀b∈S,b∉T → rank a<rank b := by
  obtain ⟨K,ks,kl⟩ := exists_subset_card_eq enough
  obtain ⟨T,ht,least⟩ := exists_min_image (S.powersetCard lam) (fun Y=>∑b∈Y,rank b)
    ⟨K,mem_powersetCard.mpr ⟨ks,kl⟩⟩
  obtain ⟨ts,tl⟩ := mem_powersetCard.mp ht
  refine ⟨T,ts,tl,?_⟩
  intro a ha b hb outside
  have out : b∉T.erase a := fun h=>outside (mem_of_mem_erase h)
  have size := card_erase_of_mem ha
  have fresh : insert b (T.erase a) ∈ S.powersetCard lam := by
    refine mem_powersetCard.mpr ⟨insert_subset hb (erase_subset _ _ |>.trans ts),?_⟩
    rw [card_insert_of_notMem out];have pos := card_pos.mpr ⟨a,ha⟩;omega
  have replace := least _ fresh
  rw [sum_insert out] at replace
  have s := add_sum_erase T rank ha
  have ne : rank a ≠ rank b := fun h=>outside ((inj (ts ha) hb h) ▸ ha)
  omega

omit [DecidableEq E] in
theorem ranked_prefix {N : ℕ} [Fintype E] (ord : E≃Fin N) (S : Finset E)
    (first : ∀i∈S,∀j,j∉S → ord i<ord j) :
    univ.filter (fun i=>(ord i).val<S.card)=S := by
  have room : S.card≤N := (card_le_univ S).trans_eq (by rw [Fintype.card_congr ord,Fintype.card_fin])
  let T := univ.filter (fun i=>(ord i).val<S.card)
  have size : T.card=S.card := by
    have mapEq : T = (univ : Finset (Fin S.card)).map ((Fin.castLEEmb room).trans ord.symm.toEmbedding) := by
      ext i
      simp only [T,mem_filter,mem_univ,true_and,mem_map]
      constructor
      · intro small
        refine ⟨⟨(ord i).val,small⟩,?_⟩
        apply ord.injective; simp
      · rintro ⟨j,eq⟩
        have rank := congrArg (fun i=>(ord i).val) eq
        change _ < S.card
        simp [←rank]
    rw [mapEq,card_map,card_univ,Fintype.card_fin]
  apply eq_of_subset_of_card_le _ size.ge
  intro i hi
  by_contra outside
  have sub : S⊆T := by
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _,(show (ord j).val<(ord i).val from first j hj i outside).trans (mem_filter.mp hi).2⟩
  exact outside (eq_of_subset_of_card_le sub size.le ▸ hi)

theorem initial_of_ranked {V : Type} [DecidableEq V] (Q : Finset (Finset V))
    (ord : Q≃Fin Q.card) (S : Finset Q) (first : ∀i∈S,∀j,j∉S → ord i<ord j) :
    initial Q ord S.card=S.map (Function.Embedding.subtype _) := by
  unfold initial
  rw [show Q.attach=(univ : Finset Q) by simp,ranked_prefix ord S first,map_eq_image]
  rfl

end DesignThresholds.Process
