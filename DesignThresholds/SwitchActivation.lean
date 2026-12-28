module

public import DesignThresholds.SwitchStates
public import DesignThresholds.RoleActivation

@[expose] public section

/-! Activate any compatible choice of states on the current switch tickets. -/
noncomputable section
namespace DesignThresholds.Switch.RoleHistory
open Finset Shared RefinedAbsorption
open scoped Classical
variable {q r n : ℕ} {A T : Type*} [Fintype A] [DecidableEq A] [Zero A] [DecidableEq T]
variable {sw : Pattern q r A} {host : Finset (Finset (Fin n))} {H : Finset (Role sw × Finset (Fin n))}
variable {N : ℕ} {D ν C : ℝ} {p : RoleDraw sw host H N D ν C}

variable {V : Type} [DecidableEq V]
variable {physical : Finset (Finset V)} {samples : Finset (Role sw × Finset V)}
variable {draw : Prepared univ (powersetCard r) physical samples N D ν C}

private theorem sample_subset {I E : Type*} [DecidableEq I] [DecidableEq E] (host : Finset E) (H : Finset (I×E)) (i : I) :
    roleSample host H i ⊆ host := filter_subset ..

theorem used_subset_on (s : PhysicalHistory draw n) (mask : Finset (Finset V))
    (hosted : ∀ B∈physical,B.powersetCard r⊆mask) (extras : ∀ u∈s.visits,u.faces r⊆mask) : s.used⊆mask := by
  apply union_subset _ (biUnion_subset.mpr (fun u hu => extras u (List.mem_toFinset.mp hu)))
  apply biUnion_subset.mpr
  intro i _ f ki
  obtain ⟨B,state⟩ := (draw.service i (mem_univ _)).initial_state
  obtain ⟨P,_,_,act⟩ := (draw.service i (mem_univ _)).witness state
  obtain ⟨T,sub,_,cover⟩ := act ∅ (empty_subset _)
  have inCover : f∈covered (powersetCard r) T := cover ▸ mem_union_left _ ki
  obtain ⟨e,he,inside⟩ := (mem_covered _).mp inCover
  exact hosted e (sample_subset physical samples i (sub he)) inside

theorem used_subset (s : RoleHistory p) (mask : Finset (Finset (Fin n)))
    (hosted : ∀ B∈host,B.powersetCard r⊆mask) (extras : ∀ u∈s.visits,u.faces r⊆mask) : s.used⊆mask  := used_subset_on s mask hosted extras

theorem decomp_of_matching {r q : ℕ} {V : Type*} [DecidableEq V]
    (blocks faces : Finset (Finset V)) (size : ∀B∈blocks,B.card=q)
    (pack : Matching (powersetCard r) blocks) (eq : covered (powersetCard r) blocks=faces) :
    IsDecomposition q r faces blocks := by
  refine ⟨?_,size,?_⟩
  · intro f hf
    obtain ⟨e,_,inside⟩ := (mem_covered _).mp (eq ▸ hf)
    exact (mem_powersetCard.mp inside).2
  · intro f rank
    have one : (blocks.filter (f⊆·)).card≤1 := card_le_one.mpr (fun e he g hg =>
      pack (mem_filter.mp he).1 (mem_filter.mp hg).1 (mem_powersetCard.mpr ⟨(mem_filter.mp he).2,rank⟩)
        (mem_powersetCard.mpr ⟨(mem_filter.mp hg).2,rank⟩))
    have pos : f∈faces ↔ 0<(blocks.filter (f⊆·)).card := by
      rw [←eq,mem_covered,card_pos]
      constructor
      · rintro ⟨b,hb,hf⟩; exact ⟨b,mem_filter.mpr ⟨hb,(mem_powersetCard.mp hf).1⟩⟩
      · rintro ⟨b,hb⟩; exact ⟨b,(mem_filter.mp hb).1,mem_powersetCard.mpr ⟨(mem_filter.mp hb).2,rank⟩⟩
    change (blocks.filter (f⊆·)).card=_
    by_cases fIn : f∈faces
    · rw [ite_eq_left fIn]; exact Nat.le_antisymm one (pos.mp fIn)
    · rw [ite_eq_right fIn]; exact Nat.eq_zero_of_not_pos (fun h => fIn (pos.mpr h))

/-- Current ticket indices may form any subfamily of the persistent history.
Only the chosen root occurrences need to have pairwise disjoint boundaries.
Every published physical block comes from the supplied service and arm layers. -/
theorem activate_on (s : PhysicalHistory draw n) (ids on : Finset T) (u : T→Visit q A n V)
    (sub : on⊆ids) (visited : ∀ i∈ids,u i∈s.visits)
    (distinct : ∀ i∈ids,∀ j∈ids,i≠j → Disjoint ((u i).faces r) ((u j).faces r))
    (R layers Z : Finset (Finset V))
    (rootPack : Matching (fun i => (u i).rootFaces r) on)
    (rootCover : covered (fun i => (u i).rootFaces r) on=R) (apart : Disjoint R s.used)
    (arms : ∀ i∈on,∀ a : Arm q r,(u i).row sw (.inr a)∈layers \ Z)
    (roles : ∀ i,roleSample physical samples i⊆layers \ Z) (size : ∀ B∈physical,B.card=q) :
    ∃ B⊆layers \ Z, IsDecomposition q r (univ.biUnion draw.K ∪ ids.biUnion (fun i => (u i).faces r) ∪ R) B := by
  let localCover (i : T) := (u i).faces r ∪ (if i∈on then (u i).rootFaces r else ∅)
  let labs (i : T) := labels sw (decide (i∈on))
  let occ := (ids ×ˢ (univ : Finset (Label sw))).filter (fun t => t.2∈labs t.1)
  let block (t : T×Label sw) := (u t.1).row sw t.2
  let kind (t : T×Label sw) : Option (Role sw) := t.2.elim some (fun _ => none)
  let rows (t : T×Label sw) := (block t).powersetCard r
  have mem {i l} : (i,l)∈occ ↔ i∈ids ∧ l∈labs i := by simp [occ]
  have loc (i : T) := (u i).state sw (decide (i∈on))
  have cov (i : T) : covered (fun l => rows (i,l)) (labs i)=localCover i := by simpa [localCover] using (loc i).2
  have atRow (i : T) (l) (hl:l∈labs i) {f} (row:f∈rows (i,l)) : f∈localCover i :=
    cov i ▸ (mem_covered _).mpr ⟨l,hl,row⟩
  have split {i : T} {f} (hf : f∈localCover i) : f∈(u i).faces r ∨ i∈on ∧ f∈(u i).rootFaces r := by
    by_cases hi : i∈on <;> simpa [localCover,hi] using hf
  have old {i f} (hi:i∈ids) (hf:f∈(u i).faces r) : f∈s.used :=
    mem_union_right _ (mem_biUnion.mpr ⟨u i,List.mem_toFinset.mpr (visited i hi),hf⟩)
  have root {i f} (hi:i∈on) (hf:f∈(u i).rootFaces r) : f∈R := rootCover ▸ (mem_covered _).mpr ⟨i,hi,hf⟩
  have direct : Matching rows occ := by
    rintro ⟨i,l⟩ il ⟨j,k⟩ jk f fl fk
    obtain ⟨hi,hl⟩ := mem.mp il
    obtain ⟨hj,hk⟩ := mem.mp jk
    by_cases eq : i=j
    · subst j; exact Prod.ext rfl ((loc i).1 hl hk fl fk)
    · rcases split (atRow i l hl fl) with w|⟨a,e⟩ <;> rcases split (atRow j k hk fk) with w'|⟨a',e'⟩
      · exact False.elim (disjoint_left.mp (distinct i hi j hj eq) w w')
      · exact False.elim (disjoint_left.mp apart (root a' e') (old hi w))
      · exact False.elim (disjoint_left.mp apart (root a e) (old hj w'))
      · exact False.elim (eq (rootPack a a' e e'))
  have coverage : covered rows occ=ids.biUnion (fun i => (u i).faces r)∪R := by
    ext f
    constructor
    · intro hit
      obtain ⟨⟨i,l⟩,inside,hit⟩ := (mem_covered _).mp hit
      obtain ⟨hi,hl⟩ := mem.mp inside
      rcases split (atRow i l hl hit) with w|⟨h,e⟩
      · exact mem_union_left _ (mem_biUnion.mpr ⟨i,hi,w⟩)
      · exact mem_union_right _ (root h e)
    · intro hf
      have insert (i) (hi:i∈ids) (atSite:f∈localCover i) : f∈covered rows occ := by
        obtain ⟨l,hl,row⟩ := (mem_covered _).mp (cov i ▸ atSite)
        exact (mem_covered _).mpr ⟨(i,l),mem.mpr ⟨hi,hl⟩,row⟩
      rcases mem_union.mp hf with w|rt
      · obtain ⟨i,hi,hw⟩ := mem_biUnion.mp w
        exact insert i hi (mem_union_left _ hw)
      · obtain ⟨i,hi,row⟩ := (mem_covered _).mp (rootCover ▸ rt)
        exact insert i (sub hi) (mem_union_right _ (by simpa only [ite_eq_left hi] using row))
  have apartK : Disjoint (univ.biUnion draw.K) (covered rows occ) := by
    rw [coverage,disjoint_union_right]
    refine ⟨?_,apart.symm.mono_left subset_union_left⟩
    apply disjoint_left.mpr
    intro f fk fw
    obtain ⟨i,hi,hw⟩ := mem_biUnion.mp fw
    exact disjoint_left.mp (s.apart _ (visited i hi)) hw fk
  have tagged : ∀ t∈occ,∀ i,kind t=some i → block t∈traceRequests (fun (v : Visit q A n V) i => v.block i) s.visits i := by
    rintro ⟨j,l|a⟩ h i eq
    · have same : l=i := Option.some.inj eq
      subst i
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨u j,visited j (mem.mp h).1,((u j).row_role sw l).symm⟩)
    · change none=some i at eq; contradiction
  obtain ⟨B,ret,matching,coveredB⟩ := draw.activate (traceRequests (fun (v : Visit q A n V) i => v.block i) s.visits) s.current s.state occ block kind direct tagged apartK
  have rawArm (t : T×Label sw) (ht : t∈occ) (hk : kind t=none) :
      block t∈layers \ Z ∧ (block t).card=q := by
    obtain ⟨j,l|a⟩ := t
    · change some l=none at hk; contradiction
    · have side := (mem_filter.mp (mem.mp ht).2).2
      change decide (j∈on)=true at side
      obtain ⟨w,hw⟩ := sw.blocks _ (mem_union_right _ (sw.arm_mem a))
      exact ⟨arms j (of_decide_eq_true side) a,by change ((sw.arm a).map _).card=q; simp [hw]⟩
  have used (b) (hb:b∈B) : b∈layers \ Z ∧ b.card=q := by
    rcases mem_union.mp (ret hb) with arm|served
    · obtain ⟨t,ht,rfl⟩ := mem_image.mp arm
      exact rawArm t (mem_filter.mp ht).1 (mem_filter.mp ht).2
    · obtain ⟨i,_,hi⟩ := mem_biUnion.mp served
      exact ⟨roles i hi,size b (sample_subset physical samples i hi)⟩
  refine ⟨B,fun b hb => (used b hb).1,decomp_of_matching B _ (fun b hb => (used b hb).2) matching ?_⟩
  change covered (powersetCard r) B=univ.biUnion draw.K∪covered rows occ at coveredB
  rw [coveredB,coverage,union_assoc]

theorem activate (s : RoleHistory p) (ids on : Finset T) (u : T→Visit q A n)
    (sub : on⊆ids) (visited : ∀ i∈ids,u i∈s.visits)
    (distinct : ∀ i∈ids,∀ j∈ids,i≠j → Disjoint ((u i).faces r) ((u j).faces r))
    (R layers Z : Finset (Finset (Fin n)))
    (rootPack : Matching (fun i => (u i).rootFaces r) on)
    (rootCover : covered (fun i => (u i).rootFaces r) on=R) (apart : Disjoint R s.used)
    (arms : ∀ i∈on,∀ a : Arm q r,(u i).row sw (.inr a)∈layers \ Z)
    (roles : ∀ i,roleSample host H i⊆layers \ Z) (size : ∀ B∈host,B.card=q) :
    ∃ B⊆layers \ Z, IsDecomposition q r (univ.biUnion p.K ∪ ids.biUnion (fun i => (u i).faces r) ∪ R) B  :=
  activate_on s ids on u sub visited distinct R layers Z rootPack rootCover apart arms roles size

end DesignThresholds.Switch.RoleHistory
