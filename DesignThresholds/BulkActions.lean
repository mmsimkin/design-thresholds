module

public import DesignThresholds.BulkSampling
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! The two kinds of labelled auxiliary alternatives in §2. Ordinary
alternatives choose one actual copy at each face, independently and uniformly.
Reserve alternatives are indexed by the single pivot copy. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Classical
namespace DesignThresholds.Bulk.Draw
variable {F C E : Type*} [DecidableEq F] [DecidableEq C]

def words (B : Finset F) (copies : F → Finset C) := Fintype.piFinset (fun j : B => copies j.val)

def pivots (B : Finset F) (copies : F → Finset C) (face : C → F) (Y : Finset F) :=
  (B.biUnion copies).filter (fun c => B.erase (face c) ⊆ Y)

abbrev Action (B : Finset F) (copies : F → Finset C) (face : C → F) (Y : Finset F) :=
  (words B copies) ⊕ (pivots B copies face Y)

def mass {B : Finset F} {copies : F → Finset C} {face : C → F} {Y : Finset F} (O P : ℝ) :
    Action B copies face Y → ℝ
  | .inl _ => O/(words B copies).card
  | .inr _ => P

/-- The number of physically different reserve alternatives at one block. -/
theorem pivot_bound (B : Finset F) (copies : F → Finset C) (face : C → F) (Y : Finset F)
    (lam : ℕ) (cap : ∀ j ∈ B, (copies j).card ≤ lam) :
    (pivots B copies face Y).card ≤ B.card*lam := by
  apply (Finset.card_le_card (Finset.filter_subset ..)).trans
  apply Finset.card_biUnion_le.trans
  simpa using Finset.sum_le_sum cap

theorem action_budget (B : Finset F) (copies : F → Finset C) (face : C → F) (Y : Finset F)
    {O P : ℝ} (ho : 0 ≤ O) (hp : 0 ≤ P) (lam : ℕ) (cap : ∀ j ∈ B, (copies j).card ≤ lam) :
    ∑ a : Action B copies face Y, mass O P a ≤ O+(B.card*lam:ℕ)*P := by
  rw [Fintype.sum_sum_type]
  simp only [mass,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
  apply add_le_add _ (mul_le_mul_of_nonneg_right (by exact_mod_cast pivot_bound B copies face Y lam cap) hp)
  by_cases h : (words B copies).card = 0
  · simpa [h] using ho
  · field_simp; rfl

/-- A physical categorical law exists whenever the per-block auxiliary rate
pays the ordinary weight and the pivot budget at that block. -/
def weights (bd : E → Finset F) (copies : F → Finset C) (face : C → F) (Y : Finset F)
    (pMain pAux O P : E → ℝ) (hm : ∀ i, 0 ≤ pMain i ∧ pMain i ≤ 1) (ha : ∀ i, 0 ≤ pAux i ∧ pAux i ≤ 1)
    (ho : ∀ i, 0 ≤ O i) (hp : ∀ i, 0 ≤ P i) (lam : ℕ) (cap : ∀ f, (copies f).card ≤ lam)
    (budget : ∀ i, O i+((bd i).card*lam:ℕ)*P i ≤ pAux i) :
    ActionWeights (fun i => Action (bd i) copies face Y) where
  main := pMain
  aux := pAux
  action i := mass (O i) (P i)
  main_mem := hm
  aux_mem := ha
  nonneg i a := by cases a with
                  | inl w => exact div_nonneg (ho i) (Nat.cast_nonneg _)
                  | inr c => exact hp i
  budget i := (action_budget _ _ _ _ (ho i) (hp i) lam (fun j _ => cap j)).trans (budget i)

def ordinaryEdge {B : Finset F} {copies : F → Finset C} (w : words B copies) :=
  Finset.univ.image w.val

def reserveEdge {B : Finset F} {copies : F → Finset C} {face : C → F} {Y : Finset F}
    (designated : F → C) (c : pivots B copies face Y) :=
  insert c.val ((B.erase (face c.val)).image designated)

def ordHits (B : Finset F) (copies : F → Finset C) (face : C → F) (Y : Finset F) (c : C) :
    Finset (Action B copies face Y) := Finset.univ.filter (Sum.elim (fun w => c ∈ ordinaryEdge w) (fun _ => False))

def resPivots (B : Finset F) (copies : F → Finset C) (face : C → F) (Y : Finset F) (c : C) :
    Finset (Action B copies face Y) := Finset.univ.filter (Sum.elim (fun _ => False) (fun p => p.val=c))

/-- Exact marginal ordinary action mass at a labelled demand copy.
Empty ordinary words have zero assigned ordinary rate by the support premise. -/
theorem ordinary_mass (B : Finset F) (copies : F → Finset C) (face : C → F) (Y : Finset F)
    (projects : ∀ j c, c ∈ copies j → face c=j) {c : C} (hc : c ∈ copies (face c))
    (O P : ℝ) (support : O ≠ 0 → ∀ f ∈ B, (copies f).Nonempty) :
    ∑ a ∈ ordHits B copies face Y c, mass O P a =
      if face c ∈ B then O/(copies (face c)).card else 0 := by
  classical
  rw [ordHits,Finset.sum_filter,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,mass,ite_false,Finset.sum_const_zero,add_zero]
  by_cases yes : face c ∈ B
  · rw [ite_eq_left yes]
    let j : B := ⟨face c,yes⟩
    have term (w : words B copies) : c ∈ ordinaryEdge w ↔ w.val j = c := by
      constructor
      · intro h
        obtain ⟨l,_,hl⟩ := Finset.mem_image.mp h
        have eql : j=l := Subtype.ext ((congrArg face hl).symm.trans (projects l.val _ (Fintype.mem_piFinset.mp w.property l)))
        simpa only [eql] using hl
      · intro h
        exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,h⟩
    simp_rw [term]
    rw [Finset.sum_coe_sort (words B copies) (fun w => if w j=c then O/(words B copies).card else 0),
      ← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    have cnt := Fintype.card_filter_piFinset_eq_of_mem (fun l : B => copies l.val) j hc
    have all := Finset.mul_prod_erase Finset.univ (fun l : B => (copies l.val).card) (Finset.mem_univ j)
    change (Finset.filter _ (words B copies)).card = _ at cnt
    have relation : (copies (face c)).card*(Finset.filter (fun w => w j=c) (words B copies)).card = (words B copies).card := by
      rw [cnt]; exact all.trans (Fintype.card_piFinset _).symm
    by_cases hO : O=0
    · simp [hO]
    · have wp : (words B copies).Nonempty := Fintype.piFinset_nonempty.mpr (fun l => support hO l l.property)
      have cc := Nat.cast_pos (α := ℝ) |>.mpr (Finset.card_pos.mpr ⟨c,hc⟩)
      have nr : ((copies (face c)).card:ℝ)*((Finset.filter (fun w => w j=c) (words B copies)).card:ℝ) =
          (words B copies).card := by exact_mod_cast relation
      field_simp [cc.ne',(Nat.cast_pos (α := ℝ) |>.mpr wp.card_pos).ne']
      nlinarith only [nr,congrArg (fun z : ℝ => O*z) nr]
  · rw [ite_eq_right yes]
    apply Finset.sum_eq_zero
    intro w _
    have nothit : c ∉ ordinaryEdge w := by
      intro h
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
      exact yes ((hj ▸ projects j.val _ (Fintype.mem_piFinset.mp w.property j)) ▸ j.property)
    rw [ite_eq_right nothit]

/-- Each pivot whose side faces belong to Y contributes exactly P, even for
several copies of the same pivot face. -/
theorem pivot_mass (B : Finset F) (copies : F → Finset C) (face : C → F) (Y : Finset F)
    (projects : ∀ f c, c ∈ copies f → face c=f) {c : C} (hc : c ∈ copies (face c)) (O P : ℝ) :
    ∑ a ∈ resPivots B copies face Y c, mass O P a =
      if face c ∈ B ∧ B.erase (face c) ⊆ Y then P else 0 := by
  classical
  rw [resPivots,Finset.sum_filter,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,mass,ite_false,Finset.sum_const_zero,zero_add]
  rw [Finset.sum_coe_sort (pivots B copies face Y) (fun a => if a=c then P else 0)]
  have mem : c ∈ pivots B copies face Y ↔ face c ∈ B ∧ B.erase (face c) ⊆ Y := by
    rw [pivots,Finset.mem_filter,Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨f,hf,hc'⟩,side⟩
      exact ⟨projects f c hc' ▸ hf,side⟩
    · rintro ⟨h,s⟩
      exact ⟨⟨_,h,hc⟩,s⟩
  simp [mem]


def resSides (B : Finset F) (copies : F → Finset C) (face : C → F) (Y : Finset F)
    (designated : F → C) (z : C) : Finset (Action B copies face Y) :=
  Finset.univ.filter (Sum.elim (fun _ => False)
    (fun p => z ∈ (B.erase (face p.val)).image designated))

/-- A designated side copy can receive reserve mass only from its physical
star, with at most dλ pivot alternatives per block. -/
theorem side_mass (B : Finset F) (copies : F → Finset C) (face : C → F) (Y : Finset F)
    (designated : F → C) (base : ∀ f, face (designated f)=f) (lam : ℕ)
    (cap : ∀ f ∈ B, (copies f).card ≤ lam) (O P : ℝ) (pnon : 0 ≤ P) (z : C) :
    ∑ a ∈ resSides B copies face Y designated z,mass O P a ≤ if face z ∈ B then (B.card*lam:ℕ)*P else 0 := by
  classical
  rw [resSides,Finset.sum_filter,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,mass,ite_false,Finset.sum_const_zero,zero_add]
  by_cases h : face z ∈ B
  · rw [ite_eq_left h]
    apply (Finset.sum_le_sum (g := fun _ => P) (fun _ _ => by split_ifs <;> first | exact pnon | exact le_rfl)).trans
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast pivot_bound B copies face Y lam cap) pnon
  · rw [ite_eq_right h]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro y _
    apply ite_eq_right
    intro hit
    obtain ⟨f,hf,hz⟩ := Finset.mem_image.mp hit
    apply h
    rw [← hz,base]
    exact Finset.mem_of_mem_erase hf

def test {A : E → Type*} [∀ i, Fintype (A i)] (select : ∀ i, Finset (A i)) (i : E) :
    Finset (Outcome (A i)) := Finset.univ.filter (fun v => ∃ a ∈ select i, v.2=some (some a))

variable [Fintype E]

/-- Actual expected ordinary degree. The aggregate weighting identity to
which the ordinary fractional construction applies is explicit. -/
theorem ordinary_mean (bd : E → Finset F) (copies : F → Finset C) (face : C → F) (Y : Finset F)
    (projects : ∀ f c, c ∈ copies f → face c=f) {c : C} (hc : c ∈ copies (face c))
    (W : ActionWeights (fun i => Action (bd i) copies face Y)) (scale : ℝ) (w P : E → ℝ)
    (spec : ∀ i a,W.action i a=mass (scale*w i) (P i) a)
    (supp : ∀ i, scale*w i ≠ 0 → ∀ f ∈ bd i,(copies f).Nonempty) :
    Product.countMean W.law (test (fun i => ordHits (bd i) copies face Y c)) =
      scale*(∑ i ∈ Product.star bd (face c), w i)/(copies (face c)).card := by
  classical
  unfold test
  rw [W.action_mean]
  simp_rw [spec]
  simp_rw [ordinary_mass _ copies face Y projects hc _ _ (supp _)]
  rw [Product.star,← Finset.sum_filter]
  simp only [div_eq_mul_inv,← Finset.sum_mul,← Finset.mul_sum]

/-- Exact expected pivot degree from the number of physical extensions whose
other faces all lie in Y. -/
theorem pivot_mean (bd : E → Finset F) (copies : F → Finset C) (face : C → F) (Y : Finset F)
    (projects : ∀ f c, c ∈ copies f → face c=f) {c : C} (hc : c ∈ copies (face c))
    (W : ActionWeights (fun i => Action (bd i) copies face Y)) (O : E → ℝ) (P : ℝ)
    (spec : ∀ i a,W.action i a=mass (O i) P a) :
    Product.countMean W.law (test (fun i => resPivots (bd i) copies face Y c)) =
      (Finset.univ.filter (fun i => face c ∈ bd i ∧ (bd i).erase (face c) ⊆ Y)).card*P := by
  classical
  unfold test
  rw [W.action_mean]
  simp_rw [spec,pivot_mass _ copies face Y projects hc _ _]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]

/-- Actual expected designated side degree, uniformly over the pivot choices.
A star of size ≤n^s and pivot weight D^(1−ξ/2)/(2λdn^s) gives the reserve cap
hypothesis D^(1−ξ/2)/2. -/
theorem designated_mean (bd : E → Finset F) (copies : F → Finset C) (face : C → F) (Y : Finset F)
    (designated : F → C) (base : ∀ f, face (designated f)=f) (lam d : ℕ)
    (cap : ∀ f, (copies f).card ≤ lam) (width : ∀ i, (bd i).card ≤ d)
    (W : ActionWeights (fun i => Action (bd i) copies face Y)) (O : E → ℝ) (P : ℝ)
    (spec : ∀ i a,W.action i a=mass (O i) P a) (pnon : 0 ≤ P) (z : C) :
    Product.countMean W.law (test (fun i => resSides (bd i) copies face Y designated z)) ≤
      (Product.star bd (face z)).card*((d*lam:ℕ)*P) := by
  classical
  unfold test
  rw [W.action_mean]
  simp_rw [spec]
  apply (Finset.sum_le_sum (fun i _ => side_mass (bd i) copies face Y designated base lam (fun f _ => cap f) (O i) P pnon z)).trans
  rw [← Finset.sum_filter]
  apply (Finset.sum_le_sum (g := fun _ => ((d*lam:ℕ):ℝ)*P) (fun i _ =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mul_le_mul_right lam (width i))) pnon)).trans_eq
  simp [Product.star]

end DesignThresholds.Bulk.Draw
