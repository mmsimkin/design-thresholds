module

public import DesignThresholds.SignedCorners

@[expose] public section

/-! Restricting a box on one face type to a second type. A full tuple
splits into its coordinates in the current type and in its complement. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset PartiteBox
open scoped Classical
variable {ι V : Type*} [Fintype ι]

def inside (I J : Finset ι) : Finset I := univ.filter (fun i => i.val∈J)

omit [Fintype ι] in
theorem inside_card (I J : Finset ι) : (inside I J).card=(I∩J).card := by
  let emb : I↪ι := Function.Embedding.subtype _
  have eq : (inside I J).map emb=I∩J := by
    ext i
    constructor
    · intro h
      obtain ⟨u,hu,rfl⟩ := mem_map.mp h
      exact mem_inter.mpr ⟨u.property,(mem_filter.mp hu).2⟩
    · intro h
      obtain ⟨hi,hj⟩ := mem_inter.mp h
      exact mem_map.mpr ⟨⟨i,hi⟩,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩
  rw [←eq,card_map]

theorem split_size (I J : Finset ι) : (inside I J).card+(inside Iᶜ J).card=J.card := by
  rw [inside_card,inside_card]
  have disj : Disjoint (I∩J) (Iᶜ∩J) := disjoint_left.mpr (fun _ h t => (mem_compl.mp (mem_inter.mp t).1) (mem_inter.mp h).1)
  have eq : (I∩J)∪(Iᶜ∩J)=J := by ext;simp;tauto
  rw [←card_union_of_disjoint disj,eq]

omit [Fintype ι] in
theorem inside_proper {I J : Finset ι} (size : I.card=J.card) (ne : I≠J) : ¬(univ : Finset I)⊆inside I J := by
  intro all
  apply ne
  apply eq_of_subset_of_card_le _ size.ge
  intro i hi
  exact (mem_filter.mp (all (mem_univ (⟨i,hi⟩ : I)))).2

def paste (I : Finset ι) (x : I→V) (y : (Iᶜ : Finset ι)→V) (i : ι) :=
  if h : i∈I then x ⟨i,h⟩ else y ⟨i,mem_compl.mpr h⟩

theorem paste_agrees (I J : Finset ι) (x : I→V) (y : (Iᶜ : Finset ι)→V) (w : ι→V) :
    Peaks.agrees J (paste I x y) w ↔
      Peaks.agrees (inside I J) x (fun i => w i) ∧ Peaks.agrees (inside Iᶜ J) y (fun i => w i) := by
  constructor
  · intro h
    constructor
    · intro i hi
      simpa [paste,i.property] using h i.val (mem_filter.mp hi).2
    · intro i hi
      simpa [paste,mem_compl.mp i.property] using h i.val (mem_filter.mp hi).2
  · rintro ⟨a,b⟩ i hi
    by_cases h : i∈I
    · exact (dite_eq_left h).trans (a ⟨i,h⟩ (mem_filter.mpr ⟨mem_univ _,hi⟩))
    · exact (dite_eq_right h).trans (b ⟨i,mem_compl.mpr h⟩ (mem_filter.mpr ⟨mem_univ _,hi⟩))

def full [Nonempty V] (I : Finset ι) (u : I→V) := paste I u (fun _ => Classical.choice inferInstance)

theorem full_eq [Nonempty V] (I : Finset ι) (u : I→V) (i : I) : full I u i=u i := by simp [full,paste,i.property]

omit [Fintype ι] in
theorem agrees_iff (I : Finset ι) (x w : ι→V) :
    (fun i : I => x i)=(fun i : I => w i) ↔ Peaks.agrees I x w :=
  ⟨fun h i hi => congrFun h ⟨i,hi⟩,fun h => funext (fun i => h i i.property)⟩

omit [Fintype ι] in
theorem fiber_inside {R : Type*} [AddCommMonoid R] [Fintype V] (I J : Finset ι) (x : (I→V)→R) (w : ι→V) :
    (∑ v∈univ.filter (fun v : I→V => Peaks.agrees (inside I J) v (fun i => w i)),x v)=
      marginal (inter_subset_left (s₁:=I) (s₂:=J)) x (fun i => w i) := by
  unfold marginal
  congr 1
  ext v
  simp only [mem_filter,mem_univ,true_and]
  constructor
  · intro h
    funext i
    exact h ⟨i.val,(mem_inter.mp i.property).1⟩ (mem_filter.mpr ⟨mem_univ _,(mem_inter.mp i.property).2⟩)
  · intro h i hi
    exact congrFun h ⟨i.val,mem_inter.mpr ⟨i.property,(mem_filter.mp hi).2⟩⟩

end DesignThresholds.PartiteList
