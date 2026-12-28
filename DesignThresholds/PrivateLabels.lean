module

public import DesignThresholds.CopyPairing

@[expose] public section

/-! Place separate copies on private labels indexed by the physical occurrence.
Only the named root is identified with previously assigned labels. -/
namespace DesignThresholds.Template.Copies
open ReservePattern
variable {q r : ℕ} {I V : Type*} 
variable (root : Finset (Fin q))

def placePoint (i : I) (e : Finset V) (g : fixed root ≃ e) : Position q ↪ V ⊕ (I × Position q) where
  toFun x := if h : x ∈ fixed root then Sum.inl (g ⟨x,h⟩).val else Sum.inr (i,x)
  inj' := by
    intro x y h
    dsimp only at h
    by_cases hx : x ∈ fixed root <;> by_cases hy : y ∈ fixed root <;> simp only [hx,hy,dite_eq_left] at h
    · exact congrArg Subtype.val (g.injective (Subtype.ext (Sum.inl.inj h)))
    · cases h
    · cases h
    · exact (Prod.mk.inj (Sum.inr.inj h)).2

def familyMap {A B : Type*} (p : A ↪ B) (F : Finset (Finset A)) :=
  F.map (Finset.mapEmbedding p).toEmbedding

theorem root_image (i : I) (e : Finset V) (g : fixed root ≃ e) :
    (fixed root).map (placePoint root i e g) = e.map (Function.Embedding.inl : V ↪ V ⊕ (I × Position q)) := by
  ext x
  constructor
  · rintro h
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp h
    exact Finset.mem_map.mpr ⟨(g ⟨v,hv⟩).val,(g ⟨v,hv⟩).property,by simp [placePoint,hv]⟩
  · intro h
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp h
    obtain ⟨z,equal⟩ := g.surjective ⟨v,hv⟩
    exact Finset.mem_map.mpr ⟨z.val,z.property,by simp [placePoint,z.property,equal]⟩

/-- Every old physical vertex of an image face lies inside that copy's own
ingredient face. This holds even when distinct ingredients share vertices. -/
theorem old_inside {i : I} {e : Finset V} (g : fixed root ≃ e) (named : Finset (Position q)) {v : V}
    (hv : Sum.inl v ∈ named.map (placePoint root i e g)) : v∈e := by
  obtain ⟨z,_,eq⟩ := Finset.mem_map.mp hv
  by_cases hz : z ∈ fixed root
  · have val : (g ⟨z,hz⟩).val = v := by simpa [placePoint,hz] using eq
    exact val ▸ (g ⟨z,hz⟩).property
  · simp [placePoint,hz] at eq

theorem named_disjoint {i j : I} (ne : i ≠ j) {e f : Finset V} (g : fixed root ≃ e) (h : fixed root ≃ f)
    (F G : Finset (Finset (Position q))) (fresh : ∀ t∈F, ∃ z∈t, z∉fixed root) :
    Disjoint (familyMap (placePoint root i e g) F) (familyMap (placePoint root j f h) G) := by
  apply Finset.disjoint_left.mpr
  intro t ht hu
  obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp ht
  obtain ⟨u,_,eq⟩ := Finset.mem_map.mp hu
  obtain ⟨z,zs,zf⟩ := fresh s hs
  have mem : placePoint root i e g z ∈ u.map (placePoint root j f h) := by
    rw [show u.map (placePoint root j f h) = s.map (placePoint root i e g) from eq]
    exact Finset.mem_map.mpr ⟨z,zs,rfl⟩
  obtain ⟨v,_,vp⟩ := Finset.mem_map.mp mem
  by_cases vf : v ∈ fixed root
  · simp [placePoint,vf,zf] at vp
  · simp only [placePoint,Function.Embedding.coeFn_mk,dite_eq_right vf,dite_eq_right zf,Sum.inr.injEq,Prod.mk.injEq] at vp
    exact ne vp.1.symm


section Image
variable {A B : Type*} [DecidableEq A] [DecidableEq B]
private theorem indicator_family_map (p : A ↪ B) (E : Finset (Finset A)) (t : Finset A) :
    indicator (familyMap p E) (t.map p) = indicator E t := by
  have mem : t.map p ∈ familyMap p E ↔ t ∈ E := by
    change (Finset.mapEmbedding p).toEmbedding t ∈ E.map (Finset.mapEmbedding p).toEmbedding ↔ _
    exact Finset.mem_map' _
  simp [indicator,mem]
omit [DecidableEq A] in
private theorem indicator_outside (p : A ↪ B) (E : Finset (Finset A)) (t : Finset B)
    (outside : ¬∃ u : Finset A, u.map p = t) : indicator (familyMap p E) t = 0 :=
  ite_eq_right (by rintro ht; obtain ⟨u,_,eq⟩ := Finset.mem_map.mp ht; exact outside ⟨u,eq⟩)
end Image

/-- Physical identities hold at every queried face after an embedding, including
queries containing vertices outside the named pattern. -/
theorem placed_identities {B : Type*} [DecidableEq B] (p : Position q ↪ B)
    (hr : root ∈ ordinary q r) (T : Finset B) :
    (indicator (familyMap p (negative (r:=r) root)) T +
        indicator {(fixed root).map p} T = indicator (((block root root).map p).powersetCard r) T) ∧
    (indicator (familyMap p (positive (r:=r) root)) T -
        indicator {(fixed root).map p} T =
      (∑ f ∈ (ordinary q r).erase root, indicator (((block root f).map p).powersetCard r) T) -
        indicator (((block root root).map p).powersetCard r) T) := by
  classical
  have singleton : {(fixed root).map p} = familyMap p {fixed root} := by rw [familyMap,Finset.map_singleton]; rfl
  have boundary (f) : ((block root f).map p).powersetCard r = familyMap p ((block root f).powersetCard r) :=
    Finset.powersetCard_map _ _ _
  simp_rw [singleton,boundary]
  by_cases inRange : ∃ u : Finset (Position q), u.map p = T
  · obtain ⟨u,rfl⟩ := inRange
    simp_rw [indicator_family_map]
    exact ⟨negative_identity root hr u,positive_identity root hr u⟩
  · simp [fun E => indicator_outside p E T inRange]

end DesignThresholds.Template.Copies
