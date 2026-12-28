module

public import DesignThresholds.TowerCycles
public import DesignThresholds.GraphPoincare

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Cut expansion in the union of all graph levels. There are four children
of every vertex in the preceding top level. The expansion of the last
horizontal graph suffices, with a constant independent of the height. -/
noncomputable section
namespace DesignThresholds.PartiteBox.Tower
open Finset
open scoped Classical
variable {V U A E F : Type*} [Fintype V] [Fintype U] [Fintype A] [Fintype E] [Fintype F]

def topSet {A V : Type*} [Fintype A] (top : A→V) (W : Finset V) := univ.filter (fun a => top a∈W)

def Charges (ends : E→V×V) (top : A→V) : Prop :=
  ∀ W : Finset V,3*W.card≤4*(topSet top W).card+(cut ends W).card

theorem base_charge (ends : E→V×V) : Charges ends id := by
  intro W
  have eq : topSet id W=W := by ext;simp [topSet]
  rw [eq];omega

omit [Fintype V] in
theorem attach_charges (old : E→V×V) (new : F→U×U) (top : A→V) (parent : U→A)
    (four : ∀ a:A,(univ.filter (fun u => parent u=a)).card=4) (before : Charges old top) :
    Charges (attachEnds old new (top ∘ parent)) Sum.inr := by
  intro W
  let L := W.toLeft
  let R := W.toRight
  let wanted := topSet top L
  let children := univ.filter (fun u => parent u∈wanted)
  let missing := children\R
  have count : 4*wanted.card=children.card := by
    have fiber := sum_card_fiberwise_eq_card_filter univ wanted parent
    simpa only [four,sum_const,nsmul_eq_mul,mul_comm] using! fiber
  have csize : children.card≤R.card+missing.card := by
    have sub : children⊆R∪missing := by
      intro u hu
      by_cases hr : u∈R
      · exact mem_union_left _ hr
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hu,hr⟩)
    exact (card_le_card sub).trans (card_union_le ..)
  let all := cut (attachEnds old new (top ∘ parent)) W
  have charged : (cut old L).disjSum ((∅ : Finset F).disjSum missing)⊆all := by
    rintro (e|f|u) he
    · simpa [all,cut,cross,attachEnds,L] using inl_mem_disjSum.mp he
    · exact (notMem_empty f (inl_mem_disjSum.mp (inr_mem_disjSum.mp he))).elim
    · obtain ⟨child,out⟩ := mem_sdiff.mp (inr_mem_disjSum.mp (inr_mem_disjSum.mp he))
      have left := (mem_filter.mp (mem_filter.mp child).2).2
      exact mem_filter.mpr ⟨mem_univ _,Or.inl ⟨mem_toLeft.mp left,fun hr => out (mem_toRight.mpr hr)⟩⟩
  have costs := card_le_card charged
  simp only [card_disjSum,card_empty,zero_add] at costs
  have after : topSet (Sum.inr : U→V⊕U) W=R := by ext u;simp [topSet,R]
  have prev := before L
  change 3*L.card≤4*wanted.card+_ at prev
  have size : L.card+R.card=W.card := card_toLeft_add_card_toRight
  rw [after]
  change 3*W.card≤4*R.card+all.card
  omega

/-- Uniform horizontal expansion on the top and the vertical charging
inequality imply expansion on every cut of the whole tower. -/
theorem expansion (ends : E→V×V) (top : A→V) (lifted : F→E) (injective : Function.Injective lifted)
    (topEnds : F→A×A) (preserve : ∀ f,ends (lifted f)=(top (topEnds f).1,top (topEnds f).2))
    (charge : Charges ends top) {a : ℝ} (ap : 0<a)
    (expands : ∀ C : Finset A,2*C.card≤Fintype.card A → a*C.card≤((cut topEnds C).card:ℝ))
    (W : Finset V) (small : 2*W.card≤Fintype.card V) :
    (3*a/(4+a))*W.card≤((cut ends W).card:ℝ) := by
  let X := univ\W
  have full : X.card+W.card=Fintype.card V := by simpa [X] using card_sdiff_add_card_eq_card (subset_univ W)
  have comp : cut ends X=cut ends W := by ext e;simp only [X,cut,mem_filter,mem_sdiff,mem_univ,cross,true_and,not_not];tauto
  have topCut (C : Finset V) (few : 2*(topSet top C).card≤Fintype.card A) :
      a*(topSet top C).card≤((cut ends C).card:ℝ) := by
    exact (expands _ few).trans (Nat.cast_le.mpr (card_le_card_of_injOn lifted (fun f hf => by
      simpa [cut,cross,topSet,preserve] using hf) injective.injOn))
  have card : (topSet top X).card+(topSet top W).card=Fintype.card A := by
    simpa [topSet,X,add_comm] using card_filter_add_card_filter_not (s:=(univ:Finset A)) (fun a => top a∈W)
  have compare (C : Finset V) (w : W.card≤C.card) (few : 2*(topSet top C).card≤Fintype.card A)
      (same : cut ends C=cut ends W) : 3*a*W.card≤((cut ends W).card:ℝ)*(4+a) := by
    have h := Nat.cast_le (α:=ℝ).mpr (charge C)
    push_cast at h
    have hi := topCut C few
    rw [same] at hi h
    nlinarith only [mul_le_mul_of_nonneg_left h ap.le,hi,mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ).mpr w)
      (show 0≤3*a by linarith only [ap])]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith only [ap] : 0<4+a)]
  by_cases low : 2*(topSet top W).card≤Fintype.card A
  · exact compare W le_rfl low rfl
  · exact compare X (by omega) (by omega) comp

end DesignThresholds.PartiteBox.Tower
