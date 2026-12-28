module

public import DesignThresholds.PartiteListShuffle

@[expose] public section

/-! Total current mass of a link prescription and simultaneous physical degrees
after independent shuffling of the private labels. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset
open scoped Classical
variable {ι V F R : Type*} [Fintype ι] [Fintype V] [Fintype F]

def offEquiv (i : ι) (S : Finset (Other i)) : (offType i S → V) ≃ (S → V) where
  toFun := offAssign i S
  invFun v j := v ⟨⟨j.val, fun e => absent i S ((congrArg (fun k : ι => k ∈ offType i S) e).mp j.property)⟩, by obtain ⟨k,hk,eq⟩ := mem_map.mp j.property; exact (show k = ⟨j.val,_⟩ from Subtype.ext eq) ▸ hk⟩
  left_inv v := by funext j; rfl
  right_inv v := by funext j; rfl

omit [Fintype ι] in
theorem total_link [AddCommMonoid R] (i : ι) (S : Finset (Other i)) (C : Rows ι V R) (u : S → V) :
    (∑ a, linkRows i a C S u) =
      marginal (show offType i S ⊆ upType i S from subset_insert ..)
        (C (upType i S)) ((offEquiv i S).symm u) := by
  let g (p : V × (S → V)) := if p.2 = u then C (upType i S) ((upEquiv i S).symm p) else 0
  symm
  unfold marginal
  simp only [sum_filter]
  calc _ = ∑ p,g p := by
         apply Fintype.sum_equiv (upEquiv i S)
         intro v
         have eq : restrict (show offType i S ⊆ upType i S from subset_insert ..) v = (offEquiv i S).symm u ↔
             ((upEquiv i S) v).2 = u := by
           rw [← (offEquiv i S).apply_eq_iff_eq,Equiv.apply_symm_apply]
           rfl
         by_cases h : ((upEquiv i S) v).2 = u <;> simp only [g,Equiv.symm_apply_apply,eq,h,ite_true,ite_false]
       _ = _ := by
         rw [Fintype.sum_prod_type]
         simp [g,linkRows]

/-- Original positions of a block on an old alphabet and a private pool. -/
def oldPlaces (b : ι → V ⊕ F) := univ.filter (fun j => (b j).isLeft)

theorem original_zero (r : ℕ) (L : (ι → V ⊕ F) → ℕ)
    (support : ∀ b, L b ≠ 0 → (oldPlaces b).card ≤ r)
    (S : Finset ι) (large : r < S.card) (v : S → V) :
    project S L (fun j => .inl (v j)) = 0 := by
  letI : DecidableEq (V ⊕ F) := Classical.decEq _
  apply sum_eq_zero
  intro b hb
  by_contra live
  have sub : S ⊆ oldPlaces b := by
    intro j hj
    have eq := congrFun (mem_filter.mp hb).2 ⟨j,hj⟩
    simp [oldPlaces,eq]
  exact large.not_ge ((card_le_card sub).trans (support b live))

namespace Sharing

theorem aggregate_old (i : ι) (h : ℕ) (C : Rows ι V ℕ) (L : V → (Other i → V ⊕ F) → ℕ)
    (old : ∀ a (S : Finset (Other i)), S.card = h+1 → ∀ u,
      project S (L a) (fun j => .inl (u j)) ≤ linkRows i a C S u)
    {M : ℝ} (ridge : ∀ (T S : Finset ι) (sub : S ⊆ T), T.card = h+2 → S.card = h+1 →
      ∀ u, ((marginal sub (C T) u : ℕ) : ℝ) ≤ M) (t : Test (Other i) V F)
    (sz : (scope (strip t)).card = h+1) : ((∑ a, oldCount (L a) t : ℕ):ℝ) ≤ M := by
  obtain ⟨u,eq⟩ := old_total L t
  rw [eq]
  apply (Nat.cast_le.mpr (sum_le_sum (fun a _ => old a _ sz u))).trans
  rw [total_link]
  exact ridge _ _ _ (by rw [up_card,sz]) (by simpa [offType] using sz) _

end Sharing
end DesignThresholds.PartiteList
