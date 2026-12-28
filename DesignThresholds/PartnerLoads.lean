module

public import DesignThresholds.ChoicePieces

@[expose] public section

/-! The list of possible balanced pieces containing a specified atom has
bounded size, independently of the number of copies of its physical face. -/
noncomputable section
namespace DesignThresholds.PartiteList.Choices
open Finset PartiteBox
open scoped Classical
variable {F T : Type} [Fintype F] [Fintype T] {rows : T→Finset F} {X : Finset F} (G : Network rows X)

def nearLeft (f : F) (a : Minus G f) := univ.filter ((G f).near a)
def nearRight (f : F) (b : Plus G f) := univ.filter (fun a => (G f).near a b)

def leftIndex (f : F) (a : Minus G f) (b : ↥(nearLeft G f a)) : Piece G :=
  .inr ⟨f,⟨(a,b.val),(mem_filter.mp b.property).2⟩⟩

def rightIndex (f : F) (b : Plus G f) (a : ↥(nearRight G f b)) : Piece G :=
  .inr ⟨f,⟨(a.val,b),(mem_filter.mp a.property).2⟩⟩

def otherPieces (a : Atom G) : Finset (Piece G) := match a with
  | ⟨f,.inl n⟩ => univ.image (leftIndex G f n)
  | ⟨f,.inr p⟩ => univ.image (rightIndex G f p)

omit [Fintype F] in
theorem other_size (a : Atom G) (ll : ∀ f n,(nearLeft G f n).card≤119) (rr : ∀ f p,(nearRight G f p).card≤119) :
    (otherPieces G a).card≤119 := by
  rcases a with ⟨f,n|p⟩
  · exact card_image_le.trans (by simpa using ll f n)
  · exact card_image_le.trans (by simpa using rr f p)

theorem pair_included {f : F} (e : PairAt G f) (a : Atom G) (h : a∈members G (.inr ⟨f,e⟩)) :
    Sum.inr ⟨f,e⟩∈otherPieces G a := by
  rcases mem_insert.mp h with h|h
  · subst a
    exact mem_image.mpr ⟨⟨e.val.2,mem_filter.mpr ⟨mem_univ _,e.property⟩⟩,mem_univ _,rfl⟩
  · obtain rfl := mem_singleton.mp h
    exact mem_image.mpr ⟨⟨e.val.1,mem_filter.mpr ⟨mem_univ _,e.property⟩⟩,mem_univ _,rfl⟩

theorem member_load (a : Atom G) (ll : ∀ f n,(nearLeft G f n).card≤119) (rr : ∀ f p,(nearRight G f p).card≤119) :
    (univ.filter (fun j : Piece G => a∈members G j)).card≤120 := by
  let own := (owner G a).toFinset.image (Sum.inl : T×Bool→Piece G)
  have subset : univ.filter (fun j : Piece G => a∈members G j)⊆own∪otherPieces G a := by
    intro j h;rcases j with c|⟨f,e⟩
    · have eq : owner G a=some c := (mem_filter.mp (mem_filter.mp h).2).2
      exact mem_union_left _ (mem_image.mpr ⟨c,by simp [eq],rfl⟩)
    · exact mem_union_right _ (pair_included G e a (mem_filter.mp h).2)
  have one : own.card≤1 := by cases eq : owner G a <;> simp [own,eq]
  exact (card_le_card subset).trans ((card_union_le ..).trans (Nat.add_le_add one (other_size G a ll rr)))

end DesignThresholds.PartiteList.Choices
