module

public import DesignThresholds.ChoiceTerminals

@[expose] public section

/-! The potential pieces of one filling list. Each copy has one block
owner or is an auxiliary/actual terminal. Pair pieces have fixed endpoints
in the same physical face. -/
noncomputable section
namespace DesignThresholds.PartiteList.Choices
open Finset PartiteBox
open scoped Classical
variable {F T : Type} [Fintype T] {rows : T→Finset F} {X : Finset F} (G : Network rows X)

abbrev Minus (f : F) := Touch rows f ⊕ (G f).Extra
abbrev Plus (f : F) := Right rows X f ⊕ (G f).Extra
abbrev At (f : F) := Minus G f ⊕ Plus G f
abbrev Atom := (f : F) × At G f

def owner (a : Atom G) : Option (T×Bool) :=
  match a.2 with
  | .inl (.inl t) => some (t.val,true)
  | .inr (.inl (.inl t)) => some (t.val,false)
  | _ => none

def actual (a : Atom G) : Bool :=
  match a.2 with
  | .inr (.inl (.inr _)) => true
  | _ => false

def positive (a : Atom G) : Bool :=
  match a.2 with
  | .inr _ => true
  | .inl _ => false

abbrev PairAt (f : F) := {edge : Minus G f × Plus G f // (G f).near edge.1 edge.2}
abbrev Piece := (T×Bool) ⊕ ((f : F) × PairAt G f)

def negAtom (f : F) (a : Minus G f) : Atom G := ⟨f,.inl a⟩
def posAtom (f : F) (a : Plus G f) : Atom G := ⟨f,.inr a⟩

def members [Fintype F] (j : Piece G) : Finset (Atom G) :=
  match j with
  | .inl c => univ.filter (fun a => owner G a=some c)
  | .inr ⟨f,e⟩ => {negAtom G f e.val.1,posAtom G f e.val.2}

def entry (t : T) (b : Bool) (f : ↥(rows t)) : Atom G := ⟨f.val,
  if b then .inl (.inl ⟨t,f.property⟩) else .inr (.inl (.inl ⟨t,f.property⟩))⟩

omit [Fintype T] in
theorem owner_entry (t : T) (b : Bool) (f : ↥(rows t)) : owner G (entry G t b f)=some (t,b) := by
  cases b <;> rfl

theorem choice_members [Fintype F] (t : T) (b : Bool) :
    members G (.inl (t,b))=univ.image (entry G t b) := by
  ext a
  constructor
  · intro ha
    have h : owner G a=some (t,b) := (mem_filter.mp ha).2
    rcases a with ⟨f,a⟩
    rcases a with (x|x)
    · rcases x with (u|x)
      · obtain ⟨t',h'⟩ := u
        change some (t',true)=some (t,b) at h
        cases h;exact mem_image.mpr ⟨⟨f,h'⟩,mem_univ _,rfl⟩
      · cases h
    · rcases x with (u|x)
      · rcases u with (u|a)
        · obtain ⟨t',h'⟩ := u
          change some (t',false)=some (t,b) at h
          cases h;exact mem_image.mpr ⟨⟨f,h'⟩,mem_univ _,rfl⟩
        · cases h
      · cases h
  · intro ha;obtain ⟨f,_,rfl⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨mem_univ _,owner_entry ..⟩

theorem member_size [Fintype F] (d : ℕ) (bound : ∀ t,(rows t).card≤d) (j : Piece G) :
    (members G j).card≤ max d 2 := by
  rcases j with (⟨t,b⟩|⟨f,e⟩)
  · rw [choice_members]
    exact card_image_le.trans (by simpa using (bound t).trans (le_max_left d 2))
  · exact (card_le_two ..).trans (le_max_right ..)

theorem local_cost (f : F) (cost : Fintype.card (G f).Extra≤585*(2*(univ.filter (fun t => f∈rows t)).card+(if f∈X then 1 else 0))) :
    Fintype.card (At G f)≤1171*(2*(univ.filter (fun t => f∈rows t)).card+(if f∈X then 1 else 0)) := by
  simp only [At,Minus,Plus,Right,Touch,Actual,Fintype.card_sum,Fintype.card_fin,
    Fintype.card_subtype] at *
  omega

end DesignThresholds.PartiteList.Choices
