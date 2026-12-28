module

public import DesignThresholds.RealizedUnits

@[expose] public section

/-! The signed filling gives two actual partitions of the same physical
copies, with divisibility and a common old root on every piece. -/
namespace DesignThresholds.Template.Copies
open Signed RefinedAbsorption RefinedAbsorption.Absorber17 Finset
variable {V M : Type} [DecidableEq V] [DecidableEq M]
variable {U old : Finset V} {q r : ℕ} {w : Weights V} {J : Finset (Finset V)} {p : V ↪ M}

private theorem occurrence_nonzero {o : Occ V} (ho : o∈occurrences U q w) : w o.1≠0 := by
  have bound := ((mem_occurs ..).mp ho).2
  intro h
  simp [h] at bound

private theorem cell_rank {o : Occ V} (ho : o∈occurrences U q w) {f : Finset V}
    (hf : f∈o.1.powersetCard r) : f∈U.powersetCard r := by
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hf
  exact mem_powersetCard.mpr ⟨sub.trans (mem_powersetCard.mp ((mem_occurs ..).mp ho).1).1,sz⟩

theorem UnitCopies.cell_divides (d : UnitCopies U old q r w J p) {o : Occ V}
    (ho : o∈occurrences U q w) : Divisible d.ambient q r (indicator ((cell r o).biUnion d.atom)) := by
  classical
  have data := mem_powersetCard.mp ((mem_occurs ..).mp ho).1
  let all := genuine J ∪ (occurrences U q w).biUnion (cell r)
  have incl (f) (hf : f∈o.1.powersetCard r) : (f,some o)∈all :=
    mem_union_right _ (mem_biUnion.mpr ⟨o,ho,(mem_cell ..).mpr ⟨rfl,hf⟩⟩)
  rw [cell,image_biUnion]
  apply mapped_occurrence _ p o.1 q r ((Finset.map_subset_map.mpr data.1).trans d.ingredients) data.2
    _ (if w o.1 < 0 then 1 else -1)
  · intro f hf g hg ne
    exact d.separate _ (incl _ hf) _ (incl _ hg) (fun eq => ne (congrArg Prod.fst eq))
  · intro f hf
    have sub := (mem_powersetCard.mp hf).1
    by_cases lt : w o.1 < 0
    · have slot : some o ∈ posSlots (occurrences U q w) w J f :=
        mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨ho,sub,lt⟩))
      simpa [lt] using d.plus f (cell_rank ho hf) _ slot
    · have gt : 0 < w o.1 := lt_of_le_of_ne (le_of_not_gt lt) (Ne.symm (occurrence_nonzero ho))
      have slot : some o ∈ negSlots (occurrences U q w) w f :=
        mem_image_of_mem _ (mem_filter.mpr ⟨ho,sub,gt⟩)
      simpa [lt] using d.minus f (cell_rank ho hf) _ slot

theorem UnitCopies.group_old (d : UnitCopies U old q r w J p) (part : Finset (UnitLabel V)) (e : Finset V)
    (subset : part ⊆ genuine J ∪ (occurrences U q w).biUnion (cell r))
    (bounded : ∀ a∈part, a.1 ∩ old ⊆ e) :
    vertexSet (part.biUnion d.atom) ∩ old.map p ⊆ e.map p := by
  intro v hv
  obtain ⟨belongs,oldv⟩ := mem_inter.mp hv
  obtain ⟨t,ht,vt⟩ := mem_sup.mp belongs
  obtain ⟨a,ha,ta⟩ := mem_biUnion.mp ht
  exact (map_subset_map.mpr (bounded a ha)) (d.old_inside _ (subset ha) t ta (mem_inter.mpr ⟨vt,oldv⟩))

private theorem genuine_image (d : UnitCopies U old q r w J p) :
    (genuine J).biUnion d.atom = gmap p J := by
  ext t
  simp only [genuine,image_biUnion,mem_biUnion,mem_gmap]
  constructor
  · rintro ⟨f,hf,tf⟩
    rw [d.actual _ hf,mem_singleton] at tf
    exact ⟨f,hf,tf.symm⟩
  · rintro ⟨f,hf,rfl⟩
    exact ⟨f,hf,by simp [d.actual _ hf]⟩

/-- Both physical groupings can be chosen before attaching any absorber. -/
theorem UnitCopies.groups (d : UnitCopies U old q r w J p) (rank : J⊆U.powersetCard r)
    (fill : ∀ f∈U.powersetCard r, project U q w f = indicator J f)
    (oldSupport : ∀ B∈U.powersetCard q, w B≠0 → ∃ e∈J, B∩old ⊆ e) :
    let copied := (occurrences U q w).biUnion (cell r)
    let R := copied.biUnion d.atom
    let X := gmap p J
    ∃ off on, RootGroups q r (old.map p) X R off on (X∪R).card := by
  classical
  let O := occurrences U q w
  let C := O.biUnion (cell r)
  let all := genuine J ∪ C
  let R := C.biUnion d.atom
  let X := gmap p J
  obtain ⟨off,pairs,on,spec⟩ := unit_partitions U q r w J rank fill
  let realize := fun (part : Finset (UnitLabel V)) => part.biUnion d.atom
  have eq : all.biUnion d.atom = X∪R := by rw [show all=genuine J∪C from rfl,union_biUnion,genuine_image]
  have offp := off.realize d.atom (fun a ha b hb ne => d.separate _ (mem_union_right _ ha) _ (mem_union_right _ hb) ne)
  have onp := on.realize d.atom d.separate
  change Partition (pairs.image realize) (all.biUnion d.atom) at onp
  rw [eq] at onp
  have uniform : X ∪ R ⊆ d.ambient.powersetCard r := by
    rw [←eq]
    intro t ht
    obtain ⟨a,ha,ta⟩ := mem_biUnion.mp ht
    exact d.rank a ha ta
  have inside (z) (hz : z∈(O.image (cell r)).image realize ∪ pairs.image realize) : z⊆X∪R := by
    rcases mem_union.mp hz with h|h
    · exact (offp.inside h).trans subset_union_right
    · exact onp.inside h
  have oldBlock (o) (ho : o∈O) := oldSupport o.1 ((mem_occurs ..).mp ho).1 (occurrence_nonzero ho)
  have oldPair (f) (b) (hb : b∈negSlots O w f) : ∃ e∈J, f∩old⊆e := by
    obtain ⟨o,ho,_⟩ := mem_image.mp hb
    have h := mem_filter.mp ho
    obtain ⟨e,he,sub⟩ := oldBlock _ h.1
    exact ⟨e,he,(inter_subset_inter_right h.2.1).trans sub⟩
  refine ⟨_,_,⟨fun t ht => (mem_powersetCard.mp (uniform ht)).2,offp.disjoint,onp.disjoint,offp.cover,onp.cover,?_,
    fun z hz => card_le_card (inside z hz),?_,?_⟩⟩
  · intro z hz
    apply simple_divisible d.ambient q r z ((inside _ hz).trans uniform)
    rcases mem_union.mp hz with h|h
    · obtain ⟨_,hu,rfl⟩ := mem_image.mp h
      obtain ⟨o,ho,rfl⟩ := mem_image.mp hu
      exact d.cell_divides ho
    · obtain ⟨s,hs,rfl⟩ := mem_image.mp h
      obtain ⟨f,hf,a,ha,b,hb,es⟩ := spec s hs
      subst s
      have ia := on.inside hs (mem_insert_self ..)
      have ib := on.inside hs (mem_insert_of_mem (mem_singleton_self _))
      have ne : (f,a)≠(f,b) := by
        intro e
        exact disjoint_left.mp (slots_separate O w J f) (e ▸ (slot_mem ..).mpr ⟨rfl,ha⟩) ((slot_mem ..).mpr ⟨rfl,hb⟩)
      simpa [realize] using pair_divisible d.ambient q r _ _ (f.map p) (d.separate _ ia _ ib ne)
        (d.plus f hf a ha) (d.minus f hf b hb)
  · intro z hz
    rcases mem_union.mp hz with h|h
    · obtain ⟨_,hu,rfl⟩ := mem_image.mp h
      obtain ⟨o,ho,rfl⟩ := mem_image.mp hu
      obtain ⟨e,he,sub⟩ := oldBlock _ ho
      refine ⟨e.map p,map_mem_gmap.mpr he,d.group_old _ _ (fun a ha => mem_union_right _ (mem_biUnion.mpr ⟨o,ho,ha⟩)) ?_⟩
      rintro ⟨f,k⟩ hk
      exact (inter_subset_inter_right (mem_powersetCard.mp ((mem_cell ..).mp hk).2).1).trans sub
    · obtain ⟨s,hs,rfl⟩ := mem_image.mp h
      obtain ⟨f,_,a,_,b,hb,es⟩ := spec s hs
      obtain ⟨e,he,sub⟩ := oldPair f b hb
      refine ⟨e.map p,map_mem_gmap.mpr he,d.group_old _ _ (on.inside hs) ?_⟩
      subst s
      intro t ht
      rcases mem_insert.mp ht with h|h
      · simpa [h] using sub
      · simpa [mem_singleton.mp h] using sub
  · intro f hf
    obtain ⟨a,ha,fa⟩ := mem_biUnion.mp hf
    obtain ⟨o,ho,ac⟩ := mem_biUnion.mp ha
    obtain ⟨e,he,sub⟩ := oldBlock _ ho
    rcases a with ⟨t,k⟩
    refine ⟨d.fresh _ ha _ fa,e.map p,map_mem_gmap.mpr he,?_⟩
    exact (d.old_inside _ (mem_union_right _ ha) _ fa).trans (map_subset_map.mpr
      ((inter_subset_inter_right (mem_powersetCard.mp ((mem_cell ..).mp ac).2).1).trans sub))

end DesignThresholds.Template.Copies
