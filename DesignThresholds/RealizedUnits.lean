module

public import DesignThresholds.UnitGroups
public import DesignThresholds.RootedGroups

@[expose] public section

namespace DesignThresholds.Template.Copies
open Signed RefinedAbsorption Finset
variable {V M : Type} [DecidableEq V] [DecidableEq M]

private theorem project_indicator (A : Finset V) (r : ℕ) (L : Finset (Finset V))
    (rank : L ⊆ A.powersetCard r) (S : Finset V) :
    project A r (indicator L) S = (deg L S : ℤ) := by
  rw [project]
  simp only [indicator,←Finset.sum_filter]
  have fam : (star (A.powersetCard r) S).filter (·∈L) = L.filter (S⊆·) := by
    ext f
    simp only [star,mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨rank h.1,h.2⟩,h.1⟩⟩
  simp [fam,deg]

/-- Relate the local integer inclusion sums to divisibility of the very same
simple graph in the upstream absorber library. -/
theorem simple_divisible (A : Finset V) (q r : ℕ) (L : Finset (Finset V))
    (rank : L ⊆ A.powersetCard r) (div : Divisible A q r (indicator L)) : IsDivisible q r L := by
  intro S sz
  have eq := project_indicator A r L rank S
  by_cases inside : S ⊆ A
  · have h := div S inside sz
    rw [eq] at h
    exact_mod_cast h
  · have em : L.filter (S⊆·) = ∅ := eq_empty_iff_forall_notMem.mpr fun f hf =>
      inside ((mem_filter.mp hf).2.trans (mem_powersetCard.mp (rank (mem_filter.mp hf).1)).1)
    simp [deg,em]

theorem signed_divisible_of_simple (A : Finset V) (q r : ℕ) (L : Finset (Finset V))
    (rank : L ⊆ A.powersetCard r) (div : IsDivisible q r L) : Divisible A q r (indicator L) := by
  intro S _ hs
  rw [project_indicator A r L rank]
  exact_mod_cast div S hs

/-- Local copy data on one actual ambient set. `p` embeds the ingredient
labels, and the array is tested on the same ambient set for both signs. -/
structure UnitCopies (U old : Finset V) (q r : ℕ) (w : Weights V) (J : Finset (Finset V))
    (p : V ↪ M) where
  ambient : Finset M
  ingredients : U.map p ⊆ ambient
  atom : UnitLabel V → Finset (Finset M)
  actual : ∀ f∈J, atom (f,none) = {f.map p}
  separate : ∀ a∈genuine J ∪ (occurrences U q w).biUnion (cell r),
    ∀ b∈genuine J ∪ (occurrences U q w).biUnion (cell r), a≠b → Disjoint (atom a) (atom b)
  rank : ∀ a∈genuine J ∪ (occurrences U q w).biUnion (cell r), atom a ⊆ ambient.powersetCard r
  old_inside : ∀ a∈genuine J ∪ (occurrences U q w).biUnion (cell r),
    ∀ f ∈ atom a, f ∩ old.map p ⊆ (a.1 ∩ old).map p
  fresh : ∀ a∈(occurrences U q w).biUnion (cell r), ∀ f ∈ atom a, ¬f ⊆ old.map p
  plus : ∀ f∈U.powersetCard r, ∀ a∈posSlots (occurrences U q w) w J f,
    Divisible ambient q r (fun t => indicator (atom (f,a)) t - indicator {f.map p} t)
  minus : ∀ f∈U.powersetCard r, ∀ a∈negSlots (occurrences U q w) w f,
    Divisible ambient q r (fun t => indicator (atom (f,a)) t + indicator {f.map p} t)

omit [DecidableEq V] in
theorem mapped_occurrence (ambient : Finset M) (p : V ↪ M) (B : Finset V) (q r : ℕ)
    (inside : B.map p ⊆ ambient) (size : B.card=q) (copy : Finset V → Finset (Finset M)) (sign : ℤ)
    (sep : ∀ f∈B.powersetCard r, ∀ g∈B.powersetCard r, f ≠ g → Disjoint (copy f) (copy g))
    (congruent : ∀ f∈B.powersetCard r, Divisible ambient q r
      (fun t => indicator (copy f) t - sign * indicator {f.map p} t)) :
    Divisible ambient q r (indicator ((B.powersetCard r).biUnion copy)) := by
  classical
  let lookup := Function.extend (Finset.map p) copy (fun _ => ∅)
  have get (f : Finset V) : lookup (f.map p) = copy f := (Finset.map_injective p).extend_apply ..
  have rows : (B.map p).powersetCard r = (B.powersetCard r).image (Finset.map p) := by
    rw [powersetCard_map,Finset.map_eq_image]
    rfl
  have eq : ((B.map p).powersetCard r).biUnion lookup = (B.powersetCard r).biUnion copy := by
    rw [rows,Finset.image_biUnion]
    exact Finset.biUnion_congr rfl (fun f _ => get f)
  rw [←eq]
  apply occurrence_divisible ambient (B.map p) q r inside (by simpa using size) lookup sign
  · rw [rows]
    intro f hf g hg ne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hf
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hg
    rw [get,get]
    exact sep a ha b hb (fun h => ne (congrArg (Finset.map p) h))
  · rw [rows]
    intro f hf
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hf
    rw [get]
    exact congruent a ha

end DesignThresholds.Template.Copies
