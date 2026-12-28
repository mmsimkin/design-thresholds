module

public import DesignThresholds.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-! The named depth-two extension pattern in §7. The first component of a
position is its part, which is preserved by all block and face embeddings. -/
namespace DesignThresholds.ReservePattern

abbrev Position (q : ℕ) := Fin q × Option (Finset (Fin q))

variable {q : ℕ} (root : Finset (Fin q))

/-- The centre uses tag none. Every other first-layer face gets its own tag. -/
def tag (f : Finset (Fin q)) : Option (Finset (Fin q)) := if f = root then none else some f

private theorem tag_injective : Function.Injective (tag root) := by
  intro f g h
  by_cases hf : f = root <;> by_cases hg : g = root <;> simp_all [tag]

/-- The q-block attached at f reuses exactly its base positions on f. At f=root
this gives the entire base block, including its q−r extension positions. -/
def point (f : Finset (Fin q)) : Fin q ↪ Position q :=
  ⟨fun i => (i, if i ∈ f then none else tag root f), fun _ _ h => congrArg Prod.fst h⟩

@[simp] theorem point_apply (f : Finset (Fin q)) (i : Fin q) :
    point root f i = (i, if i ∈ f then none else tag root f) := rfl

def face (f I : Finset (Fin q)) := I.map (point root f)

def block (f : Finset (Fin q)) := face root f Finset.univ

def fixed := face root root root

def group (f : Finset (Fin q)) := face root f (Finset.univ \ f)

/-- All nonroot positions, including the free positions of the central block. -/
def free (r : ℕ) := (ordinary q r).biUnion (group root)

/-- Erase the attachment face from the boundary of every block, including
the root face of the central block. -/
def requests (r : ℕ) (f : Finset (Fin q)) :=
  ((ordinary q r).erase f).map (Finset.mapEmbedding (point root f)).toEmbedding

def required (r : ℕ) := (ordinary q r).biUnion (requests root r)

theorem face_parts (f I : Finset (Fin q)) : (face root f I).image Prod.fst = I := by
  ext i
  simp [face, Finset.map_eq_image, Finset.image_image, Function.comp_def]

theorem requests_eq_boundary (r : ℕ) (f : Finset (Fin q)) :
    requests root r f = ((block root f).powersetCard r).erase (face root f f) := by
  exact (Finset.map_erase _ _ _).trans (by rw [block,face,Finset.powersetCard_map]; rfl)

theorem card_block (f : Finset (Fin q)) : (block root f).card = q := by simp [block,face]

theorem card_fixed : (fixed root).card = root.card := Finset.card_map _

private theorem mem_group {f : Finset (Fin q)} {i : Fin q} {t : Option (Finset (Fin q))} :
    (i,t) ∈ group root f ↔ i ∉ f ∧ t = tag root f := by
  constructor
  · intro h
    obtain ⟨k,hk,heq⟩ := Finset.mem_map.mp h
    obtain ⟨_,hn⟩ := Finset.mem_sdiff.mp hk
    change (k,if k ∈ f then none else tag root f) = (i,t) at heq
    rw [ite_eq_right hn] at heq
    cases heq
    exact ⟨hn,rfl⟩
  · rintro ⟨h,rfl⟩
    exact Finset.mem_map.mpr ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩, by simp [h]⟩

theorem groups_disjoint {f g : Finset (Fin q)} (hne : f ≠ g) : Disjoint (group root f) (group root g) := by
  apply Finset.disjoint_left.mpr
  rintro ⟨i,t⟩ hf hg
  exact hne (tag_injective root (((mem_group root).mp hf).2.symm.trans ((mem_group root).mp hg).2))

private theorem fixed_mem {i : Fin q} {t : Option (Finset (Fin q))} :
    (i,t) ∈ fixed root ↔ i ∈ root ∧ t = none := by
  constructor
  · intro h
    obtain ⟨k,hk,he⟩ := Finset.mem_map.mp h
    change (k,if k ∈ root then none else tag root root) = (i,t) at he
    rw [ite_eq_left hk] at he
    cases he
    exact ⟨hk,rfl⟩
  · rintro ⟨hi,rfl⟩
    exact Finset.mem_map.mpr ⟨i,hi,by simp [hi]⟩

theorem free_disjoint_fixed (r : ℕ) : Disjoint (free root r) (fixed root) := by
  apply Finset.disjoint_left.mpr
  rintro ⟨i,t⟩ hfree hfix
  obtain ⟨f,_,hi⟩ := Finset.mem_biUnion.mp hfree
  obtain ⟨hn,ht⟩ := (mem_group root).mp hi
  obtain ⟨hr,rfl⟩ := (fixed_mem root).mp hfix
  by_cases hf : f = root
  · exact hn (hf ▸ hr)
  · simp [tag,hf] at ht

theorem card_free (r : ℕ) : (free root r).card = (q-r)*q.choose r := by
  rw [free, Finset.card_biUnion (fun _ _ _ _ h => groups_disjoint root h)]
  calc
    _ = (ordinary q r).card*(q-r) := Finset.sum_const_nat fun f hf => by
      simp [group,face,Finset.card_sdiff_of_subset,mem_ordinary.mp hf]
    _ = _ := by rw [card_ordinary,Nat.mul_comm]

/-- For each nonattachment face, some part is outside its attachment. -/
private theorem outside {f I : Finset (Fin q)} (same : I.card = f.card) (different : I ≠ f) :
    ∃ i ∈ I, i ∉ f := Finset.not_subset.mp (fun s => different (Finset.eq_of_subset_of_card_le s same.ge))

private theorem requests_mem {r : ℕ} {f : Finset (Fin q)} {T : Finset (Position q)} :
    T ∈ requests root r f ↔ ∃ I : Finset (Fin q), I.card = r ∧ I ≠ f ∧ face root f I = T := by
  constructor
  · intro h
    obtain ⟨I,hI,eq⟩ := Finset.mem_map.mp h
    exact ⟨I,mem_ordinary.mp (Finset.mem_erase.mp hI).2,(Finset.mem_erase.mp hI).1,eq⟩
  · rintro ⟨I,hr,hne,rfl⟩
    exact Finset.mem_map.mpr ⟨I,Finset.mem_erase.mpr ⟨hne,mem_ordinary.mpr hr⟩,rfl⟩

theorem required_uses_free {r : ℕ} {T : Finset (Position q)} (hT : T ∈ required root r) :
    ∃ x ∈ T, x ∈ free root r := by
  obtain ⟨f,hf,ht⟩ := Finset.mem_biUnion.mp hT
  obtain ⟨I,hr,hn,rfl⟩ := (requests_mem root).mp ht
  obtain ⟨i,hi,hif⟩ := outside (hr.trans (mem_ordinary.mp hf).symm) hn
  exact ⟨point root f i, Finset.mem_map.mpr ⟨i,hi,rfl⟩,
    Finset.mem_biUnion.mpr ⟨f,hf,Finset.mem_map.mpr ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hif⟩,rfl⟩⟩⟩

private theorem child_tag {r : ℕ} {f g : Finset (Fin q)} {T : Finset (Position q)} (hf : f ≠ root)
    (hcard : f.card = r) (ht : T ∈ requests root r f) (ht' : T ∈ requests root r g) : f = g := by
  obtain ⟨I,hr,hn,rfl⟩ := (requests_mem root).mp ht
  obtain ⟨I',_,_,eq⟩ := (requests_mem root).mp ht'
  obtain ⟨i,hi,hif⟩ := outside (hr.trans hcard.symm) hn
  have hp : point root f i ∈ face root g I' := eq ▸ Finset.mem_map.mpr ⟨i,hi,rfl⟩
  obtain ⟨j,_,hpos⟩ := Finset.mem_map.mp hp
  have hij : j = i := congrArg Prod.fst hpos
  subst j
  have tags := congrArg Prod.snd hpos
  simp only [point,Function.Embedding.coeFn_mk,hif,if_false,tag,hf] at tags
  split_ifs at tags
  simp_all

/-- Different blocks contribute disjoint sets of tested faces. -/
theorem requests_disjoint {r : ℕ} {f g : Finset (Fin q)} (hf : f ∈ ordinary q r)
    (hg : g ∈ ordinary q r) (hne : f ≠ g) : Disjoint (requests root r f) (requests root r g) := by
  apply Finset.disjoint_left.mpr
  intro T ht ht'
  by_cases h : f = root
  · exact hne ((child_tag root (fun h' => hne (h.trans h'.symm)) (mem_ordinary.mp hg) ht' ht).symm)
  · exact hne (child_tag root h (mem_ordinary.mp hf) ht ht')

theorem card_required (r : ℕ) : (required root r).card = q.choose r*(q.choose r - 1) := by
  rw [required,Finset.card_biUnion (fun _ hf _ hg h => requests_disjoint root hf hg h)]
  calc
    _ = (ordinary q r).card * (q.choose r - 1) := Finset.sum_const_nat fun f hf => by
      rw [requests,Finset.card_map,Finset.card_erase_of_mem hf,card_ordinary]
    _ = _ := by rw [card_ordinary]

theorem required_rank {r : ℕ} {T : Finset (Position q)} (hT : T ∈ required root r) :
    T.card = r ∧ (T.image Prod.fst).card = r := by
  obtain ⟨f,_,ht⟩ := Finset.mem_biUnion.mp hT
  obtain ⟨I,hr,_,rfl⟩ := (requests_mem root).mp ht
  exact ⟨(Finset.card_map _).trans hr, by rw [face_parts,hr]⟩

/-- The intersection of an attached block and the centre is precisely its
attachment. The central index is excluded since its block is the centre. -/
theorem block_inter_centre {f : Finset (Fin q)} (hf : f ≠ root) :
    block root f ∩ block root root = face root f f := by
  ext x
  obtain ⟨i,t⟩ := x
  simp only [block,face,Finset.mem_inter, Finset.mem_map]
  constructor
  · rintro ⟨⟨j,_,h⟩,⟨k,_,hk⟩⟩
    have hji : j = i := congrArg Prod.fst h
    have hki : k = i := congrArg Prod.fst hk
    subst j
    subst k
    have ht := congrArg Prod.snd h
    have ht' := congrArg Prod.snd hk
    have hi : i ∈ f := by
      by_contra ih
      simp [point,tag,ih,hf] at ht ht'
      exact Option.some_ne_none _ (ht.trans ht'.symm)
    exact ⟨i,hi,h⟩
  · rintro ⟨j,hj,h⟩
    refine ⟨⟨j,Finset.mem_univ _,h⟩,⟨j,Finset.mem_univ _,?_⟩⟩
    simpa only [point,Function.Embedding.coeFn_mk,tag,hj,if_true,ite_self] using h

/-- Exactly the fixed positions and the named free positions occur in the blocks.
Positions with an unused tag do not count as variables. -/
theorem positions_eq {r : ℕ} (hroot : root.card = r) :
    (ordinary q r).biUnion (block root) = fixed root ∪ free root r := by
  have hr := mem_ordinary.mpr hroot
  ext x
  constructor
  · intro hx
    obtain ⟨f,hf,hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    by_cases hi : i ∈ f
    · have eq : point root f i = (i,none) := by simp [hi]
      rw [eq]
      by_cases hir : i ∈ root
      · exact Finset.mem_union_left _ ((fixed_mem root).mpr ⟨hir,rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨root,hr,
          (mem_group root).mpr ⟨hir,by simp [tag]⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨f,hf,Finset.mem_map.mpr
        ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩⟩)
  · intro hx
    rcases Finset.mem_union.mp hx with hf | hf
    · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hf
      exact Finset.mem_biUnion.mpr ⟨root,hr,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
    · obtain ⟨f,hfac,hx⟩ := Finset.mem_biUnion.mp hf
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_biUnion.mpr ⟨f,hfac,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩

theorem card_positions {r : ℕ} (hroot : root.card = r) :
    ((ordinary q r).biUnion (block root)).card = r + (q-r)*q.choose r := by
  rw [positions_eq root hroot,Finset.card_union_of_disjoint (free_disjoint_fixed root r).symm,
    card_fixed,hroot,card_free]

end DesignThresholds.ReservePattern
