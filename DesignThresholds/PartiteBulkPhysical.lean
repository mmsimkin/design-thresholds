module

public import DesignThresholds.PartiteBulkHost
public import DesignThresholds.OrdinaryNibble

@[expose] public section

/-! Erasing categorical labels converts a successful draw into the two
independent physical samples required by the partite logarithmic bulk lemma. -/
noncomputable section
open Classical Finset
namespace DesignThresholds.Bulk.Partite

def Success {n q : ℕ} (r : ℕ) (m : Face q n → ℕ) (Y Z : Finset (Face q n)) (M A : Finset (host q Z)) :=
  ∃ packing ⊆ (M∪A).image Subtype.val, ∃ L⊆Y, ∀ f∈partite q n r,
    degree packing f=m f-if f∈L then 1 else 0

/-- Failure probability in the independent, physical main and auxiliary
samples. Repair-eligible blocks have rate p in the main sample, and all
nonforbidden blocks have auxiliary rate pAux. -/
def failure {n q : ℕ} (r : ℕ) (m : Face q n → ℕ) (Y Z : Finset (Face q n)) (p pAux : ℝ) :=
  ∑ M : Finset (host q Z), ∑ A : Finset (host q Z), if ¬Success r m Y Z M A then
    VariableBernoulli.weight univ M (fun i => if eligible r m Y Z i then p else 0) *
      VariableBernoulli.weight univ A (fun _ => pAux) else 0

theorem nibble {q r : ℕ} (hr : 0<r) (rq : r<q) :
    ∃ N : ℕ, ∃ ξ : ℝ, 0<ξ ∧ ξ<1/4 ∧ ∀ D : ℝ,(N:ℝ)≤D →
    ∀ {n : ℕ} (m : Face q n → ℕ) (Y Z : Finset (Face q n)), (∀ f∈Y,0 < m f) →
    ∀ (W : ActionWeights (Alt (q := q) r m Y Z)) (x : ∀ i,Outcome (Alt r m Y Z i)) (u : ℝ) (b k lam : ℕ),
      Draw.RealizedReady (bd r) (U r m Y) Prod.fst Y W (designated m) pick (eligible r m Y Z)
        u (q.choose r) b k lam D ξ x → Success r m Y Z (ActionWeights.mainSample x) (ActionWeights.auxSample x) := by
  have hd : 2 ≤ q.choose r := by
    obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q≠0)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
    rw [Nat.choose_succ_succ]
    have x := Nat.choose_pos (n := q) (k := k.succ) (by omega)
    have y := Nat.choose_pos (n := q) (k := k) (by omega)
    omega
  obtain ⟨N,ξ,hξ,small,run⟩ := repair_and_pack RefinedAbsorption.Pending.theorem_2_8 _ hd
  refine ⟨N,ξ,hξ,small,?_⟩
  intro D hD n m Y Z support W x u b k lam ready
  obtain ⟨P,part,L,lsub,count⟩ := run D hD _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ready
  have des : (Y.image (designated m)).image Prod.fst=Y := designated_faces ..
  rw [des] at lsub
  refine ⟨P.image Subtype.val,image_subset_image (part.trans (union_subset ready.main_sample ready.aux_sample)),L,lsub,?_⟩
  intro f hf
  have h := count f
  unfold U at h
  rw [des,demand_fiber (partite q n r) Y m hf] at h
  have eq : degree (P.image Subtype.val) f=(hits (bd r) P f).card := by
    unfold degree
    rw [filter_image,card_image_of_injective _ Subtype.val_injective]
    simp [hits,bd,mem_powersetCard,(mem_partite.mp hf).1]
  rw [eq]
  by_cases hy : f∈Y
  · have positive := support f hy
    by_cases hl : f∈L <;> simp [hy,hl] at h ⊢ <;> omega
  · have hl : f∉L := fun hh => hy (lsub hh)
    simpa [hy,hl] using h

theorem physical_transfer {n q r : ℕ} (m : Face q n → ℕ) (Y Z : Finset (Face q n))
    (W : ActionWeights (Alt (q := q) r m Y Z)) (good : (∀ i,Outcome (Alt r m Y Z i)) → Prop)
    {p pAux : ℝ} (wm : ∀ i,W.main i=if eligible r m Y Z i then p else 0) (wa : ∀ i,W.aux i=pAux)
    (pack : ∀ x, good x → Success r m Y Z (ActionWeights.mainSample x) (ActionWeights.auxSample x)) :
    failure (q := q) r m Y Z p pAux ≤ Product.prob W.law (fun x => ¬good x) := by
  have eq := W.physical_events (fun M A => ¬Success r m Y Z M A)
  rw [funext wm,funext wa] at eq
  have compare := Product.prob_le_of_imp W.law (fun x => ¬Success r m Y Z (ActionWeights.mainSample x) (ActionWeights.auxSample x))
    (fun x => ¬good x) (fun x no go => no (pack x go))
  apply le_trans _ compare
  rw [eq]
  unfold failure
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro M _
  apply Finset.sum_congr rfl
  intro A _
  by_cases h : Success r m Y Z M A <;> simp [h]

end DesignThresholds.Bulk.Partite
