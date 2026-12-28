module

public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.SDiff

@[expose] public section

/-!
The last deterministic step of Lemma 6 in §5. Edges are indexed, so their identities
are preserved even if the incidence representation is not injective.
-/

namespace DesignThresholds.Shared

variable {E V : Type*} [DecidableEq E] [DecidableEq V]
variable (bd : E → Finset V)

/-- The vertices incident to at least one edge of M. -/
def covered (M : Finset E) : Finset V := M.biUnion bd

/-- Two members of a matching sharing a vertex are equal. -/
def Matching (M : Finset E) : Prop :=
  ∀ ⦃e⦄, e ∈ M → ∀ ⦃f⦄, f ∈ M → ∀ ⦃v⦄, v ∈ bd e → v ∈ bd f → e = f

omit [DecidableEq E] in
theorem mem_covered {v : V} {M : Finset E} :
    v ∈ covered bd M ↔ ∃ e ∈ M, v ∈ bd e := Finset.mem_biUnion

omit [DecidableEq E] [DecidableEq V] in
theorem matching_subset {M T : Finset E} (hM : Matching bd M) (h : T ⊆ M) :
    Matching bd T := by
  intro e he f hf v hv hw
  exact hM (h he) (h hf) hv hw

theorem covered_union (M T : Finset E) :
    covered bd (M ∪ T) = covered bd M ∪ covered bd T := by
  ext v
  simp only [mem_covered, Finset.mem_union]
  constructor
  · rintro ⟨e, he | he, hv⟩
    · exact Or.inl ⟨e, he, hv⟩
    · exact Or.inr ⟨e, he, hv⟩
  · rintro (⟨e, he, hv⟩ | ⟨e, he, hv⟩)
    · exact ⟨e, Or.inl he, hv⟩
    · exact ⟨e, Or.inr he, hv⟩

/-- Removing a submatching removes exactly its covered vertices. -/
theorem covered_sdiff {M T : Finset E} (hM : Matching bd M) (h : T ⊆ M) :
    covered bd (M \ T) = covered bd M \ covered bd T := by
  ext v
  rw [Finset.mem_sdiff]
  constructor
  · intro hv
    obtain ⟨e, he, hv⟩ := (mem_covered bd).mp hv
    obtain ⟨heM, heT⟩ := Finset.mem_sdiff.mp he
    refine ⟨(mem_covered bd).mpr ⟨e, heM, hv⟩, ?_⟩
    intro ht
    obtain ⟨f, hf, hw⟩ := (mem_covered bd).mp ht
    have heq : e = f := hM heM (h hf) hv hw
    exact heT (heq.symm ▸ hf)
  · rintro ⟨hv, ht⟩
    obtain ⟨e, he, hw⟩ := (mem_covered bd).mp hv
    exact (mem_covered bd).mpr ⟨e, Finset.mem_sdiff.mpr
      ⟨he, fun heT => ht ((mem_covered bd).mpr ⟨e, heT, hw⟩)⟩, hw⟩

/-- Terminal form of the word invariant. Q is the common deletion matching.
For every activation S inside ONE P, an original matching exists which leaves
Q and the inactive edges unchanged. The other edges were retained. -/
def Terminal (J : Finset V) (retained Q P : Finset E) : Prop :=
  ∀ S ⊆ P, ∃ M : Finset E, Matching bd M ∧ covered bd M = J ∧
    Q ∪ (P \ S) ⊆ M ∧ M \ (Q ∪ (P \ S)) ⊆ retained

def Activates (retained P : Finset E) (K : Finset V) : Prop :=
  ∀ S ⊆ P, ∃ T ⊆ retained, Matching bd T ∧ covered bd T = K ∪ covered bd S

/-- The terminal invariant implies the exact activation conclusion.
The residual and disjointness are derived from the empty activation. -/
theorem extract {J : Finset V} {retained Q P : Finset E}
    (h : Terminal bd J retained Q P) (hQP : Disjoint Q P) :
    Activates bd retained P (J \ covered bd (Q ∪ P)) := by
  obtain ⟨M₀, hm₀, hj₀, hsub₀, _⟩ := h ∅ (Finset.empty_subset P)
  rw [Finset.sdiff_empty] at hsub₀
  have hqp := matching_subset bd hm₀ hsub₀
  have hcov : covered bd (Q ∪ P) ⊆ J := by
    rw [← hj₀]
    intro v hv
    obtain ⟨e, he, hw⟩ := (mem_covered bd).mp hv
    exact (mem_covered bd).mpr ⟨e, hsub₀ he, hw⟩
  intro S hS
  obtain ⟨M, hm, hj, hsub, hret⟩ := h S hS
  refine ⟨_, hret, matching_subset bd hm Finset.sdiff_subset, ?_⟩
  rw [covered_sdiff bd hm hsub, hj]
  have hs : S ⊆ Q ∪ P := fun _ he => Finset.mem_union.mpr (Or.inr (hS he))
  have hset : Q ∪ (P \ S) = (Q ∪ P) \ S := by
    ext e
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro (he | ⟨he, hne⟩)
      · exact ⟨Or.inl he, fun hmem => Finset.disjoint_left.mp hQP he (hS hmem)⟩
      · exact ⟨Or.inr he, hne⟩
    · rintro ⟨he | he, hne⟩
      · exact Or.inl he
      · exact Or.inr ⟨he, hne⟩
  rw [hset, covered_sdiff bd hqp hs]
  have hsJ : covered bd S ⊆ J := by
    intro v hv
    obtain ⟨e, he, hw⟩ := (mem_covered bd).mp hv
    exact hcov ((mem_covered bd).mpr ⟨e, hs he, hw⟩)
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_union]
  constructor
  · rintro ⟨hv, hnot⟩
    by_cases ha : v ∈ covered bd S
    · exact Or.inr ha
    · exact Or.inl ⟨hv, fun hc => hnot ⟨hc, ha⟩⟩
  · rintro (⟨hv, hnot⟩ | ha)
    · exact ⟨hv, fun hc => hnot hc.1⟩
    · exact ⟨hsJ ha, fun hc => hc.2 ha⟩

end DesignThresholds.Shared
