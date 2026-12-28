module

public import DesignThresholds.NamedUnits
public import DesignThresholds.BoundedStates

@[expose] public section

/-! The bounded rooted absorber in the ordinary case of §4. -/
noncomputable section
open scoped Classical
namespace DesignThresholds.Template
open Signed Copies RefinedAbsorption RefinedAbsorption.Absorber17 Finset

abbrev RootedVertex (V : Type) (q r : ℕ) := ExtraVertices (UnitVertex (V ⊕ Fin (q+r)) q)

instance (V : Type) (q r : ℕ) : DecidableEq (RootedVertex V q r) := by
  letI : DecidableEq (UnitVertex (V ⊕ Fin (q+r)) q) := Classical.decEq _
  exact inferInstanceAs (DecidableEq (ExtraVertices (UnitVertex (V ⊕ Fin (q+r)) q)))

def rootedInclusion (V : Type) (q r : ℕ) : V ↪ RootedVertex V q r :=
  (Function.Embedding.inl : V ↪ V ⊕ Fin (q+r)).trans
    ((Function.Embedding.inl : (V ⊕ Fin (q+r)) ↪ UnitVertex (V ⊕ Fin (q+r)) q).trans Function.Embedding.inl)

/-- A single simple extra graph admits both decompositions and meets the
old labels only within individual faces of the supplied root. The size bound
precedes the choice of the vertex type and the divisible graph, including the
empty root and isolated old labels. -/
theorem ordinary_rooted_absorber (q r h : ℕ) (hr : 1≤r) (rq : r<q) :
    ∃ b : ℕ, ∀ (V : Type) [DecidableEq V] (old : Finset V) (J : Finset (Finset V)),
      old.card≤h → J⊆old.powersetCard r → IsDivisible q r J →
      let j := rootedInclusion V q r
      ∃ E Q₀ Q₁ : Finset (Finset (RootedVertex V q r)),
        IsDecomposition q r E Q₀ ∧ IsDecomposition q r (gmap j J ∪ E) Q₁ ∧
        E.card≤b ∧ Q₀.card≤b ∧ Q₁.card≤b ∧
        ∀ f∈E, ¬f⊆old.map j ∧ ∃ e∈J, f ∩ old.map j ⊆ e.map j := by
  obtain ⟨L,fill⟩ := bounded_old_filling_uniform.{0} rq h 1
  let a := h+(q+r)+L*q.choose r*(q*(2^q+1))
  obtain ⟨b,get⟩ := bounded_states_of_units q r a hr rq
  refine ⟨b,?_⟩
  intro V _ old J bound rank div
  letI : DecidableEq (UnitVertex (V ⊕ Fin (q+r)) q) := Classical.decEq _
  let i : V ↪ V ⊕ Fin (q+r) := Function.Embedding.inl
  let O := old.map i
  let W := (univ : Finset (Fin (q+r))).map (Function.Embedding.inr : Fin (q+r) ↪ V ⊕ Fin (q+r))
  let P := gmap i J
  let U := O∪W
  have oh : O.card≤h := (card_map _).le.trans bound
  have wh : W.card=q+r := by simp [W]
  have apart : Disjoint O W := disjoint_map_inl_map_inr old univ
  have rp : P⊆O.powersetCard r := by
    intro f hf
    obtain ⟨e,he,rfl⟩ := mem_gmap.mp hf
    obtain ⟨es,ec⟩ := mem_powersetCard.mp (rank he)
    exact mem_powersetCard.mpr ⟨map_subset_map.mpr es,(card_map _).trans ec⟩
  obtain ⟨w,sol,short⟩ := fill O W oh apart wh (indicator P)
    (signed_divisible_of_simple O q r P rp (div.gmap i)) (fun e _ => by by_cases he : e∈P <;> simp [indicator,he])
  have rr : P⊆U.powersetCard r := rp.trans (powersetCard_mono subset_union_left)
  obtain ⟨c,_,capacity⟩ := named_units_of_le q r rq.le U O w P rr
  have ac : c.ambient.card≤a := capacity.trans (Nat.add_le_add
    ((card_union_le ..).trans (Nat.add_le_add oh wh.le))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ short)))
  have eq (f) (hf : f∈U.powersetCard r) : project U q w f=indicator P f := by
    rw [sol.1 _ hf,extend]
    by_cases inside : f⊆O
    · simp [inside]
    · have notMem : f∉P := fun hp => inside (mem_powersetCard.mp (rp hp)).1
      simp [inside,indicator,notMem]
  have legal (B) (hB : B∈U.powersetCard q) (nz : w B≠0) : ∃ e∈P, B∩O ⊆ e := by
    obtain ⟨e,_,nonzero,sub⟩ := sol.2 _ hB nz
    exact ⟨e,by by_contra out; simp [indicator,out] at nonzero,sub⟩
  let k := (Function.Embedding.inl : (V ⊕ Fin (q+r)) ↪ UnitVertex (V ⊕ Fin (q+r)) q).trans
    (Function.Embedding.inl : _ ↪ RootedVertex V q r)
  obtain ⟨E,Q₀,Q₁,off,on,ec,c₀,c₁,geometry⟩ := get U O w P Function.Embedding.inl c ac rr eq legal
  change IsDecomposition q r (gmap k (gmap i J) ∪ E) Q₁ at on
  rw [gmap_gmap] at on
  refine ⟨E,Q₀,Q₁,off,on,ec,c₀,c₁,?_⟩
  intro f hf
  obtain ⟨fresh,t,ht,sub⟩ := geometry f hf
  obtain ⟨e,he,rfl⟩ := mem_gmap.mp ht
  exact ⟨by simpa only [O,map_map,rootedInclusion,i,k] using fresh,e,he,
    by simpa only [O,map_map,rootedInclusion,i,k] using sub⟩

end DesignThresholds.Template
