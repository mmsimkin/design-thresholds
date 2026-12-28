module

public import DesignThresholds.CopyCongruence
public import RefinedAbsorption.Absorber17.Library

@[expose] public section

/-! Two partitions of physical copies give the two modes of a rooted absorber.
The absorber attached to a given piece remains fixed in both modes. -/
namespace DesignThresholds.Template
open RefinedAbsorption RefinedAbsorption.Absorber17 Finset
variable {V : Type} [DecidableEq V]

/-- Activate the pieces of one partition and use the smaller state for every
other piece. This statement also applies to two overlapping lists of pieces. -/
theorem assemble_partition {q r : ℕ} (rq : r ≤ q) {X R : Finset (Finset V)}
    {family active : Finset (Finset (Finset V))} {A on off : Finset (Finset V) → Finset (Finset V)}
    (attached : IsAttachedAbsorbers q r X R family A on off)
    (inside : ∀ w ∈ family, w ⊆ X ∪ R) (use : active ⊆ family)
    (partition : (active : Set (Finset (Finset V))).PairwiseDisjoint id) :
    IsDecomposition q r (family.biUnion A ∪ active.biUnion id)
      (family.biUnion fun w => if w∈active then on w else off w) := by
  classical
  let state := fun w => if w∈active then A w ∪ w else A w
  have covers : family.sup state = family.biUnion A ∪ active.biUnion id := by
    ext f
    simp only [state,mem_sup,mem_union,mem_biUnion,id_eq]
    constructor
    · rintro ⟨w,hw,hh⟩
      split_ifs at hh with ha
      · rcases mem_union.mp hh with h|h
        · exact Or.inl ⟨w,hw,h⟩
        · exact Or.inr ⟨w,ha,h⟩
      · exact Or.inl ⟨w,hw,hh⟩
    · rintro (⟨w,hw,hh⟩|⟨w,hw,hh⟩)
      · exact ⟨w,hw,by split_ifs <;> simp_all⟩
      · exact ⟨w,use hw,by simp [hw,hh]⟩
  have dis : (family : Set (Finset (Finset V))).PairwiseDisjoint state := by
    intro w hw z hz neq
    have az := attached.pairwise w hw z hz neq
    have aw := disjoint_of_subset_right (inside z hz) (attached.disjoint w hw)
    have za := (disjoint_of_subset_right (inside w hw) (attached.disjoint z hz)).symm
    dsimp only [Function.onFun,state]
    split_ifs with h₁ h₂ h₂
    · exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨az,aw⟩,
        disjoint_union_right.mpr ⟨za,partition h₁ h₂ neq⟩⟩
    · exact disjoint_union_left.mpr ⟨az,za⟩
    · exact disjoint_union_right.mpr ⟨az,aw⟩
    · exact az
  have h := IsDecomposition.sup rq family state (fun w => if w∈active then on w else off w) dis (by
    intro w hw
    by_cases ha : w∈active
    · simpa [state,ha] using attached.on w hw
    · simpa [state,ha] using attached.off w hw)
  rwa [covers,Finset.sup_eq_biUnion] at h

/-- Embedding vertices preserves both the literal union of a partition and
pairwise disjointness of its groups. -/
theorem map_partition {W : Type} [DecidableEq W] (e : V ↪ W)
    (groups : Finset (Finset (Finset V))) (dis : (groups : Set (Finset (Finset V))).PairwiseDisjoint id) :
    (groups.image (gmap e) : Set (Finset (Finset W))).PairwiseDisjoint id ∧
    (groups.image (gmap e)).biUnion id = gmap e (groups.biUnion id) := by
  classical
  constructor
  · rintro _ h _ k ne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    obtain ⟨b,hb,rfl⟩ := mem_image.mp k
    exact (disjoint_gmap e).mpr (dis ha hb (fun h => ne (congrArg _ h)))
  · ext f
    simp only [mem_biUnion,mem_image,id_eq,mem_gmap]
    constructor
    · rintro ⟨_,⟨w,hw,rfl⟩,hf⟩
      obtain ⟨g,hg,rfl⟩ := mem_gmap.mp hf
      exact ⟨g,⟨w,hw,hg⟩,rfl⟩
    · rintro ⟨g,⟨w,hw,hg⟩,rfl⟩
      exact ⟨gmap e w,⟨w,hw,rfl⟩,(map_mem_gmap).mpr hg⟩


/-- The two partitions differ by the original root. Each member in either
partition has all its old vertices together in one root face. -/
structure RootGroups (q r : ℕ) (old : Finset V) (X R : Finset (Finset V))
    (off on : Finset (Finset (Finset V))) (width : ℕ) : Prop where
  rank : IsRGraph r (X ∪ R)
  off_disjoint : (off : Set (Finset (Finset V))).PairwiseDisjoint id
  on_disjoint : (on : Set (Finset (Finset V))).PairwiseDisjoint id
  off_union : off.biUnion id = R
  on_union : on.biUnion id = X ∪ R
  divisible : ∀ w∈off ∪ on, IsDivisible q r w
  size : ∀ w∈off ∪ on, w.card ≤ width
  old_piece : ∀ w∈off ∪ on, ∃ e∈X, vertexSet w ∩ old ⊆ e
  copy_geometry : ∀ f∈R, ¬f⊆old ∧ ∃ e∈X, f ∩ old ⊆ e

abbrev ExtraVertices (V : Type) := V ⊕ (Finset (Finset V) × ℕ)

private theorem disjoint_fresh (old : Finset V) (P : Finset (Finset V)) (B : ℕ) :
    Disjoint (old.map (Function.Embedding.inl : V ↪ ExtraVertices V)) (freshSet P B) := by
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hz
  obtain ⟨i,_,eq⟩ := Finset.mem_image.mp hz'
  cases eq

/-- Attach bounded absorbers to both groupings using the upstream library.
The bounds are uniform in the old labels and both decompositions use the very
same set of additional faces. -/
theorem rooted_states_of_groups (q r width : ℕ) (hr : 1≤r) (rq : r<q) :
    ∃ B : ℕ, ∀ (V : Type) [DecidableEq V] (old : Finset V) (X R : Finset (Finset V))
      (off on : Finset (Finset (Finset V))), RootGroups q r old X R off on width →
      let incl : V ↪ ExtraVertices V := Function.Embedding.inl
      ∃ extra qoff qon : Finset (Finset (ExtraVertices V)),
        IsDecomposition q r extra qoff ∧ IsDecomposition q r (gmap incl X ∪ extra) qon ∧
        extra.card ≤ R.card + (off∪on).card*B ∧ qoff.card ≤ (off∪on).card*B ∧
        qon.card ≤ (off∪on).card*B ∧
        ∀ f∈extra, ¬f ⊆ old.map incl ∧ ∃ e∈X, f ∩ old.map incl ⊆ e.map incl := by
  classical
  obtain ⟨B,attach⟩ := exists_boundedAttachedAbsorbers hr rq width
  refine ⟨B,?_⟩
  intro V _ old X R off on groups
  let incl : V ↪ ExtraVertices V := Function.Embedding.inl
  let family := off ∪ on
  let mapped := family.image (gmap incl)
  have belongs (w) (hw : w∈family) : w ⊆ X∪R := by
    intro f hf
    rcases mem_union.mp hw with ho|ho
    · apply mem_union_right
      rw [←groups.off_union]
      exact mem_biUnion.mpr ⟨w,ho,hf⟩
    · rw [←groups.on_union]
      exact mem_biUnion.mpr ⟨w,ho,hf⟩
  obtain ⟨A,Qon,Qoff,states,bounds⟩ := attach V X R family groups.rank belongs groups.divisible groups.size
  let extras := mapped.biUnion A
  have inc (w) (hw : w∈mapped) : w ⊆ gmap incl X ∪ gmap incl R := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
    rw [←gmap_union]
    exact gmap_mono incl (belongs _ hu)
  let mode := fun (xs : Finset (Finset (Finset V))) => mapped.biUnion fun w =>
    if w∈xs.image (gmap incl) then Qon w else Qoff w
  have decode (xs : Finset (Finset (Finset V))) (hx : xs ⊆ family)
      (hd : (xs : Set (Finset (Finset V))).PairwiseDisjoint id) :
      IsDecomposition q r (extras ∪ gmap incl (xs.biUnion id)) (mode xs) := by
    obtain ⟨dis,eq⟩ := map_partition incl xs hd
    rw [←eq]
    exact assemble_partition rq.le states inc (Finset.image_subset_image hx) dis
  have offState := decode off subset_union_left groups.off_disjoint
  have onState := decode on subset_union_right groups.on_disjoint
  rw [groups.off_union] at offState
  rw [groups.on_union,gmap_union] at onState
  have size (sets : Finset (Finset (ExtraVertices V)) → Finset (Finset (ExtraVertices V)))
      (each : ∀ w∈mapped, (sets w).card≤B) : (mapped.biUnion sets).card≤family.card*B := by
    calc
      _ ≤ ∑ w∈mapped, (sets w).card := card_biUnion_le
      _ ≤ ∑ _w∈mapped, B := sum_le_sum each
      _ = mapped.card*B := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ card_image_le
  have modeBound (s) : (mode s).card ≤ family.card*B := size _ (by
    intro w hw
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
    obtain ⟨h,_⟩ := bounds u hu
    split
    · exact h.card_on
    · exact h.card_off)
  have extraBound : extras.card≤family.card*B := size _ (by
    intro w hw
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
    exact (bounds u hu).1.card_edges)
  refine ⟨extras ∪ gmap incl R,mode off,mode on,offState,?_,?_,modeBound _,modeBound _,?_⟩
  · simpa only [union_comm,union_left_comm,union_assoc] using onState
  · have card : (gmap incl R).card = R.card := card_map _
    change (extras ∪ gmap incl R).card ≤ R.card + family.card*B
    exact (card_union_le ..).trans (by omega)
  · intro f hf
    rcases mem_union.mp hf with ha|ha
    · obtain ⟨_,hw,fa⟩ := mem_biUnion.mp ha
      obtain ⟨P,hP,rfl⟩ := mem_image.mp hw
      obtain ⟨hb,domain⟩ := bounds P hP
      obtain ⟨x,xf,xFresh⟩ := RefinedAbsorption.Absorber17.IsAbsorber.exists_mem_of_subset hb.absorber domain fa
      obtain ⟨e,ex,oldPiece⟩ := groups.old_piece P hP
      refine ⟨fun sub => disjoint_left.mp (disjoint_fresh old P B) (sub xf) xFresh,e,ex,?_⟩
      intro y hy
      obtain ⟨fy,oy⟩ := mem_inter.mp hy
      have rootVertex := (mem_union.mp (domain (subset_vertexSet fa fy))).resolve_right
        (disjoint_left.mp (disjoint_fresh old P B) oy)
      rw [vertexSet_gmap] at rootVertex
      obtain ⟨v,hv,rfl⟩ := mem_map.mp oy
      exact mem_map_of_mem incl (oldPiece (mem_inter.mpr ⟨(mem_map' incl).mp rootVertex,hv⟩))
    · obtain ⟨g,gr,rfl⟩ := mem_gmap.mp ha
      obtain ⟨fresh,e,ex,oldPart⟩ := groups.copy_geometry g gr
      refine ⟨fun sub => fresh (Finset.map_subset_map.mp sub),e,ex,?_⟩
      rw [←Finset.map_inter]
      exact Finset.map_subset_map.mpr oldPart

end DesignThresholds.Template
