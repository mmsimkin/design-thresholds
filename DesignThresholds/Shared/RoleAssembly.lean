module

public import DesignThresholds.Shared.UniformService

@[expose] public section

/-! Combining witnesses across roles and sampled arms at final activation (§8). -/
noncomputable section
namespace DesignThresholds.Shared

variable {I V E : Type*} [DecidableEq E] [DecidableEq V]
variable (bd : E → Finset V)

private theorem covered_biUnion (roles : Finset I) (T : I → Finset E) :
    covered bd (roles.biUnion T) = roles.biUnion (fun i => covered bd (T i)) := by
  ext v
  simp only [mem_covered,Finset.mem_biUnion]
  constructor
  · rintro ⟨e,⟨i,hi,he⟩,hv⟩
    exact ⟨i,hi,e,he,hv⟩
  · rintro ⟨i,hi,e,he,hv⟩
    exact ⟨e,⟨i,hi,he⟩,hv⟩

/-- Disjoint realized face sets permit combining the physical packings. -/
theorem matching_biUnion (roles : Finset I) (T : I → Finset E)
    (pack : ∀ i ∈ roles, Matching bd (T i))
    (sep : ∀ i ∈ roles, ∀ j ∈ roles, i ≠ j → Disjoint (covered bd (T i)) (covered bd (T j))) :
    Matching bd (roles.biUnion T) := by
  intro e he f hf v hv hw
  obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp he
  obtain ⟨j,hj,hf⟩ := Finset.mem_biUnion.mp hf
  by_cases h : i = j
  · exact pack i hi he (h ▸ hf) hv hw
  · exact False.elim (Finset.disjoint_left.mp (sep i hi j hj h)
      ((mem_covered bd).mpr ⟨e,he,hv⟩) ((mem_covered bd).mpr ⟨f,hf,hw⟩))

private theorem matching_union {A B : Finset E} (ha : Matching bd A) (hb : Matching bd B)
    (hd : Disjoint (covered bd A) (covered bd B)) : Matching bd (A ∪ B) := by
  intro e he f hf v hv hw
  rcases Finset.mem_union.mp he with h₁|h₁ <;> rcases Finset.mem_union.mp hf with h₂|h₂
  · exact ha h₁ h₂ hv hw
  · exact False.elim (Finset.disjoint_left.mp hd ((mem_covered bd).mpr ⟨e,h₁,hv⟩) ((mem_covered bd).mpr ⟨f,h₂,hw⟩))
  · exact False.elim (Finset.disjoint_left.mp hd ((mem_covered bd).mpr ⟨f,h₂,hw⟩) ((mem_covered bd).mpr ⟨e,h₁,hv⟩))
  · exact hb h₁ h₂ hv hw

/-- Choose one packing per role before specifying the active requests.
Each compatible choice of active pins and arms has a physical realization. -/
theorem realize_roles (roles : Finset I) (host retained : I → Finset E) (K : I → Finset V)
    (initial current : I → Finset (Finset E)) (pins : I → Finset E)
    (N : I → ℕ) (D ν C : I → ℝ)
    (service : ∀ i ∈ roles, Pruning.AdaptiveService bd (host i) (retained i) (K i)
      (initial i) (N i) (D i) (ν i) (C i))
    (state : ∀ i ∈ roles, Pruning.Service ((1/8)/(D i)) (initial i) (pins i) (current i)) :
    ∃ P : I → Finset E, (∀ i ∈ roles, P i ∈ current i ∧ pins i ⊆ P i) ∧
      ∀ (S : I → Finset E), (∀ i ∈ roles, S i ⊆ pins i) →
      let faces := fun i => K i ∪ covered bd (S i)
      (∀ i ∈ roles, ∀ j ∈ roles, i ≠ j → Disjoint (faces i) (faces j)) →
      ∀ (arms : Finset E), Matching bd arms → Disjoint (covered bd arms) (roles.biUnion faces) →
      ∃ T ⊆ arms ∪ roles.biUnion retained, Matching bd T ∧ covered bd T = covered bd arms ∪ roles.biUnion faces := by
  classical
  have witness (i : I) : ∃ P : Finset E, i ∈ roles → P ∈ current i ∧ pins i ⊆ P ∧
      ∀ S ⊆ pins i, ∃ T ⊆ retained i, Matching bd T ∧ covered bd T = K i ∪ covered bd S := by
    by_cases hi : i ∈ roles
    · obtain ⟨P,hp,hpins,act⟩ := (service i hi).witness (state i hi)
      exact ⟨P,fun _ => ⟨hp,hpins,act⟩⟩
    · exact ⟨∅,fun h => (hi h).elim⟩
  choose P work using witness
  refine ⟨P,fun i hi => ⟨(work i hi).1,(work i hi).2.1⟩,?_⟩
  intro S sub faces sep arms packarms apart
  have get (i : I) : ∃ T : Finset E, i ∈ roles →
      T ⊆ retained i ∧ Matching bd T ∧ covered bd T = faces i := by
    by_cases hi : i ∈ roles
    · obtain ⟨T,hT,hm,hc⟩ := (work i hi).2.2 _ (sub i hi)
      exact ⟨T,fun _ => ⟨hT,hm,hc⟩⟩
    · exact ⟨∅,fun h => (hi h).elim⟩
  choose T ht using get
  have cov : covered bd (roles.biUnion T) = roles.biUnion faces := by
    rw [covered_biUnion]
    exact Finset.biUnion_congr rfl fun i hi => (ht i hi).2.2
  have pack := matching_biUnion bd roles T (fun i hi => (ht i hi).2.1) (by
    intro i hi j hj h
    rw [(ht i hi).2.2,(ht j hj).2.2]
    exact sep i hi j hj h)
  refine ⟨arms ∪ roles.biUnion T, Finset.union_subset_union_right (by
    intro e he
    obtain ⟨i,hi,he⟩ := Finset.mem_biUnion.mp he
    exact Finset.mem_biUnion.mpr ⟨i,hi,(ht i hi).1 he⟩), matching_union bd packarms pack (cov ▸ apart), ?_⟩
  rw [covered_union,cov]

end DesignThresholds.Shared
