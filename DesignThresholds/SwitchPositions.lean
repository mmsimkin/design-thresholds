module

public import DesignThresholds.Switch

@[expose] public section

/-! The physical old labels and variable positions of an ordinary §6 switch. -/
noncomputable section
namespace DesignThresholds.Switch
open Finset
open scoped Classical
variable {q r : ℕ} {A V : Type*} [DecidableEq A] [Zero A] [Fintype A] [DecidableEq V]

abbrev Fresh (q : ℕ) (A : Type*) [Zero A] := {x : Fin q × A // x.2 ≠ 0}

def place (g : Fin q ↪ V) (f : Fresh q A → V) (x : Fin q × A) :=
  if h : x.2=0 then g x.1 else f ⟨x,h⟩

omit [Fintype A] [DecidableEq V] in
@[simp] theorem place_old (g : Fin q ↪ V) (f : Fresh q A → V) (i : Fin q) :
    place g f (i,0)=g i := by simp [place]

omit [Fintype A] [DecidableEq V] in
@[simp] theorem place_fresh (g : Fin q ↪ V) (f : Fresh q A → V) (x : Fresh q A) :
    place g f x.val = f x := by simp [place,x.property]

omit [Fintype A] [DecidableEq V] in
theorem place_injective_iff (g : Fin q ↪ V) (f : Fresh q A → V) :
    Function.Injective (place g f) ↔ Function.Injective f ∧ ∀ i, f i∉univ.map g := by
  constructor
  · intro h
    refine ⟨fun i j eq => Subtype.ext (h (by simpa only [place_fresh] using eq)),?_⟩
    intro i hi
    obtain ⟨j,_,hj⟩ := mem_map.mp hi
    have eq : i.val = (j,0) := h (by simpa only [place_fresh,place_old] using hj.symm)
    exact i.property (congrArg Prod.snd eq)
  · rintro ⟨inj,off⟩ ⟨i,a⟩ ⟨j,b⟩ eq
    by_cases ha : a=0
    · subst a
      by_cases hb : b=0
      · subst b
        exact Prod.ext (g.injective (by simpa using eq)) rfl
      · exact False.elim (off ⟨(j,b),hb⟩ (mem_map.mpr ⟨i,mem_univ _,by simpa [place,hb] using eq⟩))
    · by_cases hb : b=0
      · subst b
        exact False.elim (off ⟨(i,a),ha⟩ (mem_map.mpr ⟨j,mem_univ _,by simpa [place,ha] using eq.symm⟩))
      · exact congrArg Subtype.val (inj (show f ⟨(i,a),ha⟩=f ⟨(j,b),hb⟩ by simpa [place,ha,hb] using eq))

def oldParts (B : Finset (Fin q × A)) := univ.filter fun i => (i,0)∈B
def fixed (g : Fin q ↪ V) (B : Finset (Fin q × A)) := (oldParts B).map g
def slots (B : Finset (Fin q × A)) := (univ : Finset (Fresh q A)).filter fun x => x.val∈B

theorem place_image (g : Fin q ↪ V) (f : Fresh q A→V) (B : Finset (Fin q×A)) :
    B.image (place g f) = fixed g B ∪ (slots B).image f := by
  ext v
  constructor
  · intro hv
    obtain ⟨⟨i,a⟩,h,rfl⟩ := mem_image.mp hv
    by_cases az : a=0
    · subst a
      exact mem_union_left _ (mem_map.mpr ⟨i,by simpa [oldParts] using h,by simp⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨⟨(i,a),az⟩,by simpa [slots] using h,by simp [place,az]⟩)
  · intro hv
    rcases mem_union.mp hv with old | fresh
    · obtain ⟨i,hi,rfl⟩ := mem_map.mp old
      exact mem_image.mpr ⟨(i,0),by simpa [oldParts] using hi,by simp⟩
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp fresh
      exact mem_image.mpr ⟨i.val,by simpa [slots] using hi,by simp⟩

omit [Fintype A] [DecidableEq V] in
theorem fixed_card (g : Fin q ↪ V) (B : Finset (Fin q×A)) :
    (fixed g B).card=(B∩root q A).card := by
  have repr : graph (oldParts B) (fun _ => 0)=B∩root q A := by
    ext ⟨i,a⟩
    by_cases ha : a=0
    · subst a; simp [oldParts,root]
    · simp [oldParts,root,Ne.symm ha]
  rw [fixed,card_map,←repr,graph_card]

omit [DecidableEq V] in
theorem slots_card (g : Fin q ↪ V) (B : Finset (Fin q×A)) :
    (slots B).card=B.card-(fixed g B).card := by
  have repr : (slots B).map (Function.Embedding.subtype _) = B \ root q A := by
    ext ⟨i,a⟩
    by_cases ha : a=0
    · subst a; simp [slots,root]
    · simp [slots,root,Ne.symm ha,ha]
  have sz := congrArg card repr
  rw [card_map] at sz
  rw [sz,fixed_card,card_sdiff,inter_comm]

omit [DecidableEq V] in
theorem Pattern.block_width (sw : Pattern q r A) (hr : 0<r) (g : Fin q ↪ V)
    {B} (inBlock : B∈sw.inactive∪sw.active) :
    (fixed g B).card≤r ∧ (slots B).card=q-(fixed g B).card := by
  obtain ⟨w,word⟩ := sw.blocks B inBlock
  have size : B.card=q := by simp [word]
  refine ⟨?_,by rw [slots_card g,size]⟩
  rw [fixed_card]
  by_cases arm : ∃ I,B=sw.arm I
  · obtain ⟨I,rfl⟩ := arm
    rw [sw.arm_old,graph_card,I.property]
  · exact (sw.role_old_le hr ((mem_union.mp inBlock).imp_right (fun h => ⟨h,fun I he => arm ⟨I,he⟩⟩))).trans (Nat.sub_le ..)

theorem slots_fresh {e : Finset (Fin q×A)} (he : e∈freshFaces q r A) :
    (slots e).Nonempty := by
  obtain ⟨⟨i,a⟩,hin,hout⟩ := not_subset.mp (mem_freshFaces.mp he).2
  have an : a≠0 := by simpa [root,eq_comm] using hout
  exact ⟨⟨(i,a),an⟩,by simpa [slots] using hin⟩

end DesignThresholds.Switch
