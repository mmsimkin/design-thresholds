module

public import DesignThresholds.SwitchActivation

@[expose] public section

/-! The ordinary §8 physical absorber on the current template and ticket visits. -/
noncomputable section
namespace DesignThresholds.Switch.RoleHistory
open Finset Shared Template.TopPlacement RefinedAbsorption
open scoped Classical
variable {q r n : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Zero A]
variable {sw : Pattern q r A} {host : Finset (Site n)} {H : Finset (Role sw × Site n)}
variable {N : ℕ} {D ν C : ℝ} {p : RoleDraw sw host H N D ν C}

private theorem div_indicator {L : Finset (Site n)} (rank : L⊆ordinary n r) (h : IsDivisible q r L) :
    Robust.OrdinaryDivisible q r n (fun f => if f∈L then 1 else 0) := by
  intro i hi T ht
  obtain rfl := (mem_ordinary.mp ht).symm
  have count : (star (ordinary n r) T).filter (·∈L)=L.filter (T⊆·) := by
    ext f
    simp only [star,mem_filter]
    exact ⟨fun ⟨⟨_,tf⟩,lf⟩ => ⟨lf,tf⟩,fun ⟨lf,tf⟩ => ⟨⟨rank lf,tf⟩,lf⟩⟩
  rw [sum_boole,count]
  exact h T hi

def absorberFaces (s : RoleHistory p) (tickets : Finset (Ticket n)) (pos : ↥tickets ↪ Fin s.visits.length)
    (A₀ : Finset (Site n)) :=
  univ.biUnion p.K ∪ (univ : Finset ↥tickets).biUnion (fun i => (s.visits.get (pos i)).faces r) ∪ A₀

/-- The original physical template supplies the active tickets for each
leftover. The installed service samples and sampled arms decompose A∪L,
with one copy of each face and all blocks outside the original prohibitions. -/
theorem template_absorber (s : RoleHistory p) (tickets : Finset (Ticket n))
    (pos : ↥tickets ↪ Fin s.visits.length) (A₀ live mask layers Z : Finset (Site n)) (b : ℕ)
    (template : PhysicalOrdinary q r b live A₀ tickets)
    (ordered : ∀ i : ↥tickets,univ.map (s.visits.get (pos i)).g=i.val.2.2)
    (armSample : ∀ i : ↥tickets,∀ a : Arm q r,(s.visits.get (pos i)).row sw (.inr a)∈layers \ Z)
    (roleSampled : ∀ i,roleSample host H i⊆layers \ Z) (hostSize : ∀ B∈host,B.card=q)
    (rank : live⊆ordinary n r) (usedMask : s.used⊆mask) (rootsOff : Disjoint (A₀∪live) mask) :
    let finalA := s.absorberFaces tickets pos A₀
    Disjoint finalA live ∧ finalA⊆A₀∪mask ∧
      ∀ L⊆live, IsDivisible q r L → ∃ B⊆layers \ Z, IsDecomposition q r (finalA∪L) B := by
  intro finalA
  let u (i : ↥tickets) := s.visits.get (pos i)
  let extra := (univ : Finset ↥tickets).biUnion fun i => (u i).faces r
  have inHist (i : ↥tickets) : u i∈s.visits := List.get_mem _ _
  have extraUsed : extra⊆s.used := by
    intro f hit
    obtain ⟨i,_,fi⟩ := mem_biUnion.mp hit
    exact mem_union_right _ (mem_biUnion.mpr ⟨u i,List.mem_toFinset.mpr (inHist i),fi⟩)
  have extras : univ.biUnion p.K∪extra ⊆mask := union_subset (subset_union_left.trans usedMask) (extraUsed.trans usedMask)
  change Disjoint ((univ.biUnion p.K∪extra)∪A₀) live ∧ _ ∧ _
  refine ⟨disjoint_union_left.mpr ⟨(rootsOff.symm.mono extras subset_union_right),template.disjoint⟩,
    union_subset (extras.trans subset_union_right) subset_union_left,?_⟩
  intro L Lx div
  obtain ⟨chosen,eligible,packed,cov⟩ := template.leftovers L Lx (div_indicator (Lx.trans rank) div)
  let on := (univ : Finset ↥tickets).filter fun i => i.val∈chosen
  have boundary (i : ↥tickets) : (u i).rootFaces r=i.val.2.2.powersetCard r := congrArg (powersetCard r) (ordered i)
  have direct : Matching (fun i => (u i).rootFaces r) on := by
    intro i hi j hj f fi fj
    simp only [boundary] at fi fj
    exact Subtype.ext (packed (mem_filter.mp hi).2 (mem_filter.mp hj).2 fi fj)
  have cover : covered (fun i => (u i).rootFaces r) on=A₀∪L := by
    rw [←cov]
    ext f
    simp only [mem_covered,boundary]
    constructor
    · rintro ⟨i,hi,fi⟩; exact ⟨i.val,(mem_filter.mp hi).2,fi⟩
    · rintro ⟨t,ht,ft⟩
      exact ⟨⟨t,eligible ht⟩,mem_filter.mpr ⟨mem_univ _,ht⟩,ft⟩
  have separate (i j : ↥tickets) (ne:i≠j) : Disjoint ((u i).faces r) ((u j).faces r) := by
    have diff := pos.injective.ne ne
    rcases lt_or_gt_of_ne diff with ij|ji
    · exact List.pairwise_iff_get.mp s.distinct _ _ ij
    · exact (List.pairwise_iff_get.mp s.distinct _ _ ji).symm
  have apart := rootsOff.mono (union_subset_union_right Lx) usedMask
  obtain ⟨B,layer,good⟩ := s.activate univ on u (subset_univ _) (fun i _ => inHist i)
    (fun i _ j _ => separate i j) (A₀∪L) layers Z direct cover apart (fun i _ => armSample i) roleSampled hostSize
  exact ⟨B,layer,by simpa only [absorberFaces,finalA,←union_assoc,u] using good⟩

end DesignThresholds.Switch.RoleHistory
