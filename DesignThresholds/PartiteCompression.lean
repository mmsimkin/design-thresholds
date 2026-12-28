module

public import DesignThresholds.PartiteStage
public import DesignThresholds.GabberTower

@[expose] public section

/-! Sparse filling stages on a fixed n-label alphabet. Folding maps on different
parts are disjoint coordinate operations. Their combined fiber bound is uniform
over all stages. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset
open scoped Classical
variable {ι V A F : Type*} [Fintype ι] [Fintype V] [Fintype A]

/-- A surjective assignment of old labels to parent labels with at most b
children per parent. The quotient and remainder give the two coordinates. -/
theorem parent_partition [Nonempty A] (b : ℕ) (room : Fintype.card A ≤ Fintype.card V)
    (space : Fintype.card V ≤ b * Fintype.card A) :
    ∃ p : V → A, Function.Surjective p ∧ ∀ a, (univ.filter (p · = a)).card ≤ b := by
  let m := Fintype.card A
  let n := Fintype.card V
  have pos : 0 < m := Fintype.card_pos
  let old := Fintype.equivFin V
  let host := Fintype.equivFin A
  let p (v : V) := host.symm ⟨(old v).val % m,Nat.mod_lt _ pos⟩
  let bucket (v : V) : Fin b := ⟨(old v).val / m,
    (Nat.div_lt_iff_lt_mul pos).mpr ((old v).isLt.trans_le space)⟩
  refine ⟨p,?_,?_⟩
  · intro a
    have inside : (host a).val < n := (host a).isLt.trans_le room
    refine ⟨old.symm ⟨(host a).val,inside⟩,?_⟩
    apply host.injective
    simp only [p,Equiv.apply_symm_apply]
    exact Fin.ext (Nat.mod_eq_of_lt (host a).isLt)
  · intro a
    have inj : Set.InjOn bucket (univ.filter (p · = a) : Finset V) := by
      intro u hu v hv matchBucket
      have matchParent := (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm
      have rem := congrArg (fun t => (host t).val) matchParent
      simp only [p,Equiv.apply_symm_apply] at rem
      have div : (old u).val / m = (old v).val / m := congrArg Fin.val matchBucket
      apply old.injective
      apply Fin.ext
      rw [← Nat.mod_add_div (old u).val m,← Nat.mod_add_div (old v).val m,rem,div]
    simpa using card_le_card_of_injOn bucket (fun _ _ => mem_univ _) inj

def maskFold (S : Finset ι) (p : V → V) (i : ι) : V → V := if i ∈ S then p else id

omit [Fintype ι] in
theorem fold_insert {R : Type*} [AddCommMonoid R] (S : Finset ι) (p : V → V) (i : ι)
    (out : i ∉ S) (C : Rows ι V R) :
    pushRows (parentMap i p) (pushRows (maskFold S p) C) = pushRows (maskFold (insert i S) p) C := by
  rw [push_comp]
  congr 1
  funext j a
  by_cases eq : j=i
  · subst j;simp [parentMap,maskFold,out]
  · by_cases h : j∈S <;> simp [parentMap,maskFold,h,eq]

omit [Fintype ι] in
theorem masked_fibers (f : V → V) (b : ℕ) (pos : 0 < b) (fiber : ∀ x, (univ.filter (f · = x)).card ≤ b)
    (S : Finset ι) (j : ι) (a : V) :
    (univ.filter (fun v => maskFold S f j v = a)).card ≤ b := by
  by_cases h : j∈S
  · simpa [maskFold,h] using fiber a
  · have eq : (univ.filter (fun v => maskFold S f j v = a)) = {a} := by ext v; simp [maskFold,h]
    rw [eq,card_singleton]
    exact pos

abbrev StageAlphabet (V F : Type*) := V ⊕ (V ⊕ F)

def stageLabel (S : Finset ι) (j : ι) : V ↪ StageAlphabet V F :=
  if j∈S then Function.Embedding.inl.trans Function.Embedding.inr else Function.Embedding.inl

def stageParent (f : V → V) : StageAlphabet V F → StageAlphabet V F
  | .inl v => .inr (.inl (f v))
  | .inr w => .inr w

omit [Fintype ι] [Fintype V] in
theorem encoded_parent (S : Finset ι) (i : ι) (outside : i∉S) (f : V → V) (v : V) :
    stageParent (F := F) f (stageLabel S i v) = stageLabel (insert i S) i (f v) := by
  simp [stageLabel,stageParent,outside]

omit [Fintype ι] [Fintype V] in
theorem encoded_other (S : Finset ι) (i j : ι) (ne : j ≠ i) :
    stageLabel (V := V) (F := F) S j = stageLabel (insert i S) j := by simp [stageLabel,ne]

/-- Distinct private labels remain disjoint from both copies of the original
alphabet and from the parent labels. -/
def stageEmbedding (S : Finset ι) (j : ι) : (V⊕F) ↪ StageAlphabet V F where
  toFun := Sum.elim (stageLabel S j) (fun w => .inr (.inr w))
  inj' := by
    rintro (v|v) (w|w) eq
    · exact congrArg Sum.inl ((stageLabel S j).injective eq)
    · by_cases h : j∈S <;> simp [stageLabel,h] at eq
    · by_cases h : j∈S <;> simp [stageLabel,h] at eq
    · exact congrArg Sum.inr (Sum.inr.inj (Sum.inr.inj eq))

end DesignThresholds.PartiteList
