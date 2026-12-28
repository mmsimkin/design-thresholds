module

public import DesignThresholds.SwitchStates
public import DesignThresholds.InstallBundles

@[expose] public section

/-! The actual d root-face indices, independent arm slots and legal incidence pool. -/
noncomputable section
namespace DesignThresholds.Switch
open Finset
open scoped Classical
variable {q r n : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Zero A]

/-- Arbitrary total witness for the policy outside its set of available choices. -/
def fallbackVisit (space : q*Fintype.card A≤n) : Visit q A n := by
  let e : Fin q×A ↪ Fin n := Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using space))
  let g : Fin q ↪ Fin n := ⟨fun i => e (i,0),fun _ _ h => congrArg Prod.fst (e.injective h)⟩
  let f := fun x : Fresh q A => e x.val
  refine ⟨g,f,?_⟩
  have eq : place g f=e := by
    funext ⟨i,a⟩
    by_cases az : a=0 <;> simp [place,az,f,g] <;> rfl
  exact eq ▸ e.injective

variable {V : Type*} [DecidableEq V]

def armFace (g : Fin q ↪ V) (I : Arm q r) := I.val.map g

omit [DecidableEq V] in
theorem root_parts (g : Fin q ↪ V) {F} (hf : F∈(univ.map g).powersetCard r) :
    ∃ I : Arm q r,armFace g I=F := by
  rw [powersetCard_map] at hf
  obtain ⟨I,hI,eq⟩ := mem_map.mp hf
  exact ⟨⟨I,(mem_powersetCard.mp hI).2⟩,eq⟩

omit [DecidableEq V] in
theorem armFace_mem (g : Fin q ↪ V) (I : Arm q r) : armFace g I∈(univ.map g).powersetCard r :=
  mem_powersetCard.mpr ⟨map_subset_map.mpr (subset_univ _),(card_map g).trans I.property⟩

def armSlots (sw : Pattern q r A) (g : Fin q ↪ V) (F : Finset V) :=
  if h : F∈(univ.map g).powersetCard r then slots (sw.arm (root_parts g h).choose) else ∅

theorem slots_armFace (sw : Pattern q r A) (g : Fin q ↪ V) (I : Arm q r) :
    armSlots sw g (armFace g I)=slots (sw.arm I) := by
  rw [armSlots,dite_eq_left (armFace_mem g I)]
  exact congrArg (fun a => slots (sw.arm a)) (Subtype.ext (map_injective g (root_parts g (armFace_mem g I)).choose_spec))

omit [DecidableEq V] in
theorem fixed_arm (sw : Pattern q r A) (g : Fin q ↪ V) (I : Arm q r) :
    fixed g (sw.arm I)=armFace g I := by
  apply congrArg (Finset.map g)
  ext i
  have old := Finset.ext_iff.mp (sw.arm_old I) (i,0)
  simpa [root,oldParts] using old

omit [DecidableEq V] in
theorem arm_width (sw : Pattern q r A) (g : Fin q ↪ V) (I : Arm q r) :
    (slots (sw.arm I)).card=q-r := by
  obtain ⟨w,word⟩ := sw.blocks _ (mem_union_right _ (sw.arm_mem I))
  rw [slots_card g,fixed_arm]
  simp [armFace,I.property,word]

theorem arm_disjoint (sw : Pattern q r A) (g : Fin q ↪ V) :
    (((univ.map g).powersetCard r:Set (Finset V))).PairwiseDisjoint (armSlots sw g) := by
  intro F hF J hJ ne
  change F∈(univ.map g).powersetCard r at hF
  change J∈(univ.map g).powersetCard r at hJ
  obtain ⟨I,rfl⟩ := root_parts g hF
  obtain ⟨K,rfl⟩ := root_parts g hJ
  change Disjoint (armSlots sw g (armFace g I)) (armSlots sw g (armFace g K))
  rw [slots_armFace,slots_armFace]
  apply disjoint_left.mpr
  intro x hx hK
  have out : x.val∉root q A := by
    obtain ⟨⟨i,a⟩,az⟩ := x
    simpa [root,eq_comm] using az
  exact disjoint_left.mp (sw.arm_fresh I K (fun eq => ne (congrArg (armFace g) eq)))
    (mem_sdiff.mpr ⟨(mem_filter.mp hx).2,out⟩) (mem_sdiff.mpr ⟨(mem_filter.mp hK).2,out⟩)

def armHost (q r n : ℕ) := (ordinary n r).biUnion fun F => (star (ordinary n q) F).image (Prod.mk F)

@[simp] theorem mem_armHost {F B : Finset (Fin n)} :
    (F,B)∈armHost q r n ↔ F.card=r ∧ B.card=q ∧ F⊆B := by simp [armHost,star]

theorem arm_pool (g : Fin q ↪ Fin n) (rq : r≤q) :
    ((armHost q r n).filter (fun e => e.1∈(univ.map g).powersetCard r)).card ≤ q.choose r*n^(q-r) := by
  let roots := (univ.map g).powersetCard r
  have sz : roots.card=q.choose r := by simp [roots]
  have sub : (armHost q r n).filter (fun e => e.1∈roots) ⊆
      roots.biUnion (fun F => (star (ordinary n q) F).image (Prod.mk F)) := by
    rintro ⟨F,B⟩ h
    obtain ⟨mem,root⟩ := mem_filter.mp h
    obtain ⟨_,legal,sub⟩ := mem_armHost.mp mem
    exact mem_biUnion.mpr ⟨F,root,mem_image_of_mem _ (mem_filter.mpr ⟨mem_ordinary.mpr legal,sub⟩)⟩
  rw [←sz]
  apply (card_le_card sub).trans (card_biUnion_le_card_mul _ _ _ ?_)
  intro F hf
  have size := (mem_powersetCard.mp hf).2
  apply card_image_le.trans
  rw [card_ordinary_star F (size ▸ rq),size]
  exact (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left (Nat.sub_le ..) _)

def armCode (sw : Pattern q r A) (g : Fin q ↪ V) (f : Fresh q A→V) :=
  ArmLists.arms ((univ.map g).powersetCard r) id (armSlots sw g) f

theorem arm_at (sw : Pattern q r A) (g : Fin q ↪ V) (f : Fresh q A→V) (I : Arm q r) :
    armFace g I ∪ (armSlots sw g (armFace g I)).image f=(sw.arm I).image (place g f) := by
  rw [slots_armFace,place_image,fixed_arm]

theorem mem_armCode (sw : Pattern q r A) (g : Fin q ↪ V) (f : Fresh q A→V) (I : Arm q r) :
    (armFace g I,(sw.arm I).image (place g f))∈armCode sw g f := by
  exact mem_image.mpr ⟨armFace g I,armFace_mem g I,Prod.ext rfl (arm_at ..)⟩

theorem arm_block_size (sw : Pattern q r A) (g : Fin q ↪ V) (f : Fresh q A→V)
    (inj : Function.Injective (place g f)) {F} (hf : F∈(univ.map g).powersetCard r) :
    (F∪(armSlots sw g F).image f).card=q := by
  obtain ⟨I,rfl⟩ := root_parts g hf
  obtain ⟨w,word⟩ := sw.blocks _ (mem_union_right _ (sw.arm_mem I))
  rw [arm_at,card_image_of_injective _ inj,word,graph_card,card_univ,Fintype.card_fin]

theorem code_in_pool (sw : Pattern q r A) (g : Fin q ↪ Fin n) (f : Fresh q A→Fin n)
    (inj : Function.Injective (place g f)) : armCode sw g f⊆(armHost q r n).filter (fun e=>e.1∈(univ.map g).powersetCard r) := by
  intro p hp
  obtain ⟨F,hF,rfl⟩ := mem_image.mp hp
  exact mem_filter.mpr ⟨mem_armHost.mpr ⟨(mem_powersetCard.mp hF).2,arm_block_size sw g f inj hF,subset_union_left⟩,hF⟩

theorem slots_width (sw : Pattern q r A) (g : Fin q ↪ V) {F} (hF : F∈(univ.map g).powersetCard r) :
    (armSlots sw g F).card=q-r := by
  obtain ⟨I,rfl⟩ := root_parts g hF
  rw [slots_armFace,arm_width sw g]

end DesignThresholds.Switch
