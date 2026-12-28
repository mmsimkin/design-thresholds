module

public import DesignThresholds.DynamicHistory

@[expose] public section

/-! Generation identifiers for the actual saved tickets in the ordinary repair
service. A ticket reissued at the same site, bit and block has a new identifier. -/
noncomputable section
open Classical Finset
namespace DesignThresholds.Template.TopPlacement
variable {n q h b : ℕ} {p : DynamicPlan q h b} {original Y blocks : Finset (Site n)} {ε : ℝ}

abbrev Generation (n : ℕ) := ℕ × Ticket n

namespace Snapshot
variable (s : Snapshot p original Y blocks ε)

/-- Every rank-r face of every physical ticket is allowed in the current
snapshot. This applies separately to on- and off-state tickets. -/
theorem ticket_allowed (rq : h+1≤q) {t : Ticket n} (ht : t∈s.state.tickets) {f : Site n}
    (face : f ∈ t.2.2.powersetCard (h+1)) : f ∉ s.forbidden := by
  have current := s.state.current rq
  rcases mem_union.mp (current.1.supported t ht face) with extra | live
  · exact (current.2.1 f extra).2.1
  · have self := s.state.copies.system.identity f live
    exact (s.state.copies.system.allowed f (mem_union_left _ live) f
      (by rw [self]; exact mem_singleton_self f)).2.1

/-- Exactly one currently live generation for each actual ticket. -/
structure Tagged (k : ℕ) where
  ids : Finset (Generation n)
  physical : ids.image Prod.snd = s.state.tickets
  unique : Set.InjOn Prod.snd (ids : Set (Generation n))
  age : ∀ i∈ids, i.1 ≤ k

def initial : s.Tagged 0 where
  ids := s.state.tickets.image (Prod.mk 0)
  physical := by simp [image_image,Function.comp_def]
  unique := by
    rintro i hi j hj eq
    obtain ⟨u,_,rfl⟩ := mem_image.mp hi
    obtain ⟨v,_,rfl⟩ := mem_image.mp hj
    exact congrArg (Prod.mk 0) eq
  age := by rintro i hi; obtain ⟨u,_,rfl⟩ := mem_image.mp hi; exact le_rfl

namespace Tagged
variable {s : Snapshot p original Y blocks ε} {k : ℕ}
variable (G : s.Tagged k) (d : Batch s)
variable (large : p.order≤n) (pos : 0<ε) (small : ε≤p.tolerance) (scale : 1≤ε*n)

def kept := G.ids.filter (fun i => i.2.1∈s.state.survivors d.drops d.retired)

def births : Finset (Ticket n) := s.renewed (d.advance large pos small scale) d.drops d.retired

private theorem new_site {t : Ticket n} (ht : t∈births d large pos small scale) :
    t.1 ∉ s.state.survivors d.drops d.retired := by
  rcases t with ⟨i,bit,Q⟩
  exact (mem_sdiff.mp ((mem_issue ..).mp ht).1).2

/-- Preserve the old ID of each surviving ticket, while giving every
replacement the current birth epoch. The result represents exactly the
post-repair template computed by Batch.advance. -/
def repair : (d.advance large pos small scale).Tagged (k+1) where
  ids := G.kept d ∪ (births d large pos small scale).image (Prod.mk (k+1))
  physical := by
    ext t
    rcases t with ⟨i,bit,Q⟩
    have issuance := d.issuance large pos small scale bit i Q
    dsimp only at issuance
    rw [issuance]
    constructor
    · intro h
      obtain ⟨⟨j,t⟩,mem,rfl⟩ := mem_image.mp h
      rcases mem_union.mp mem with keep | born
      · have parts := mem_filter.mp keep
        exact Or.inr ⟨parts.2,G.physical ▸ mem_image_of_mem Prod.snd parts.1⟩
      · obtain ⟨a,ha,eq⟩ := mem_image.mp born
        have same : a=(i,bit,Q) := congrArg Prod.snd eq
        exact Or.inl (same ▸ ha)
    · rintro (new | ⟨kept,old⟩)
      · exact mem_image.mpr ⟨(k+1,_,_,_),mem_union_right _ (mem_image_of_mem _ new),rfl⟩
      · rw [← G.physical] at old
        obtain ⟨u,hu,eq⟩ := mem_image.mp old
        exact mem_image.mpr ⟨u,mem_union_left _ (mem_filter.mpr ⟨hu,by rw [eq]; exact kept⟩),eq⟩
  unique := by
    intro i hi j hj eq
    rcases mem_union.mp hi with ki | ni <;> rcases mem_union.mp hj with kj | nj
    · exact G.unique (mem_filter.mp ki).1 (mem_filter.mp kj).1 eq
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp nj
      exact False.elim (new_site d large pos small scale ha (by change i.2=a at eq; rw [← eq]; exact (mem_filter.mp ki).2))
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp ni
      exact False.elim (new_site d large pos small scale ha (by change a=j.2 at eq; rw [eq]; exact (mem_filter.mp kj).2))
    · obtain ⟨t,_,rfl⟩ := mem_image.mp ni
      obtain ⟨u,_,rfl⟩ := mem_image.mp nj
      exact congrArg (Prod.mk (k+1)) eq
  age := by
    intro i hi
    rcases mem_union.mp hi with keep | born
    · exact (G.age i (mem_filter.mp keep).1).trans (Nat.le_succ _)
    · obtain ⟨_,_,rfl⟩ := mem_image.mp born
      exact le_rfl

/-- Old-generation survival is exact; even a literally identical ticket
on a refilled site is a new installation candidate. -/
theorem old_iff {i : Generation n} (old : i.1 ≤ k) :
    i∈(G.repair d large pos small scale).ids ↔ i∈G.ids ∧ i.2.1∈s.state.survivors d.drops d.retired := by
  constructor
  · intro hi
    rcases mem_union.mp hi with keep | born
    · exact mem_filter.mp keep
    · obtain ⟨u,_,rfl⟩ := mem_image.mp born
      exact False.elim ((Nat.not_succ_le_self k) old)
  · exact fun h => mem_union_left _ (mem_filter.mpr h)

theorem ticket_mem {i : Generation n} (hi : i∈G.ids) : i.2 ∈ s.state.tickets :=
  G.physical ▸ mem_image_of_mem Prod.snd hi

/-- Retiring any root face eliminates this physical ticket from the repaired
state, including from the new generation. -/
theorem retired_invalid (rq : h+1≤q) {t : Ticket n} {f : Site n}
    (face : f ∈ t.2.2.powersetCard (h+1)) (retire : f ∈ d.retired) :
    t ∉ (d.advance large pos small scale).state.tickets := fun ht =>
  (d.advance large pos small scale).ticket_allowed rq ht face (mem_union_right _ retire)

end Tagged
end Snapshot
end DesignThresholds.Template.TopPlacement
