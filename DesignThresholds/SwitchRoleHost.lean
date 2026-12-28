module

public import DesignThresholds.SwitchAvailability
public import DesignThresholds.MaskHost
public import DesignThresholds.MaskSwitch

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! The physical §6 rainbow host contains every role of every correctly coloured switch. -/
noncomputable section
namespace DesignThresholds.Mask
open Finset Switch
open scoped Classical
variable {q r n : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Zero A]

theorem role_in_host (sw : Switch.Pattern q r A) (hr : 0<r) (g : Fin q ↪ Fin n)
    (good Z : Finset (Finset (Fin n))) (x : Finset (Fin n)→Outcome (Palette q r))
    {f : Fresh q A→Fin n} (eligible : f∈uncoloured sw g good Z) (colour : coloredPlacement g f x)
    (i : Role sw) : (roleBlock i).image (place g f)∈ordinaryHost q r good Z x := by
  obtain ⟨inj,inGood,allowed⟩ := (mem_uncoloured ..).mp eligible
  obtain ⟨member,few⟩ := role_spec sw hr i
  obtain ⟨w,word⟩ := sw.blocks _ member
  let vertex : Fin q ↪ Fin n := ⟨fun j => place g f (j,w j),fun _ _ he => congrArg Prod.fst (inj he)⟩
  have repr (I : Finset (Fin q)) : (graph I w).image (place g f)=I.map vertex := by
    simp only [graph,image_image,map_eq_image]
    rfl
  have whole : (roleBlock i).image (place g f) = univ.map vertex := by rw [word,repr]
  have fresh (I : Palette q r) : graph I.val w ∈ freshFaces q r A := by
    have size := mem_ordinary.mp I.property
    apply mem_freshFaces.mpr
    refine ⟨⟨by simpa using size,by simpa using size⟩,?_⟩
    intro old
    have inner : graph I.val w ⊆ roleBlock i := by
      rw [word]
      exact image_subset_image (subset_univ I.val)
    have small := card_le_card (subset_inter inner old)
    rw [graph_card,size] at small
    omega
  have pass (I : Palette q r) : I.val.map vertex∈good ∧ x (I.val.map vertex)=some (some I) := by
    let face : ↥(freshFaces q r A) := ⟨graph I.val w,fresh I⟩
    have tint : partColor face=I := Subtype.ext (graph_parts ..)
    exact ⟨repr _ ▸ inGood _ (fresh I),by simpa only [face,repr,tint] using colour face⟩
  let B := (roleBlock i).image (place g f)
  have size : B.card=q := by simp [B,whole]
  have decode (e) (he:e∈B.powersetCard r) : ∃ I : Palette q r,e=I.val.map vertex := by
    change e∈((roleBlock i).image (place g f)).powersetCard r at he
    rw [whole,powersetCard_map] at he
    obtain ⟨I,hi,hI⟩ := mem_map.mp he
    exact ⟨⟨I,mem_ordinary.mpr (mem_powersetCard.mp hi).2⟩,hI.symm⟩
  apply mem_filter.mpr
  refine ⟨mem_ordinary.mpr size,allowed _ member,?_,?_⟩
  · intro e he
    obtain ⟨I,rfl⟩ := decode e he
    exact (pass I).1
  · apply (rainbow_iff ..).mpr
    · constructor
      · intro e he
        obtain ⟨I,rfl⟩ := decode e he
        exact ⟨I,mem_univ _,(pass I).2⟩
      · intro e he t ht eq
        obtain ⟨I,rfl⟩ := decode e he
        obtain ⟨J,rfl⟩ := decode t ht
        rw [(pass I).2,(pass J).2] at eq
        rw [Option.some.inj (Option.some.inj eq)]
    · change (B.powersetCard r).card=(univ : Finset (Palette q r)).card
      simp [card_powersetCard,size,Palette,ordinary]

end DesignThresholds.Mask
