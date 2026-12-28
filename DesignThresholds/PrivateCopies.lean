module

public import DesignThresholds.ReservePattern

@[expose] public section

/-! The two simple signed copies of an r-face in the ordinary rooted absorber.
All signs are expressed by pointwise integer identities on physical faces. -/
namespace DesignThresholds.Template.Copies
open ReservePattern
variable {q r : ℕ} (root : Finset (Fin q))

def indicator {V : Type*} [DecidableEq V] (F : Finset V) (x : V) : ℤ :=
  if x ∈ F then 1 else 0

def negative := requests root r root
def positive := ((ordinary q r).erase root).biUnion (requests root r)

/-- The private child uses the same attachment face as the centre. -/
theorem attachment (f : Finset (Fin q)) : face root f f = face root root f := by
  unfold face
  simp only [Finset.map_eq_image]
  apply Finset.image_congr
  intro i hi
  change i ∈ f at hi
  simp [point,hi,tag]

private theorem split_boundary (f : Finset (Fin q)) (hf : f ∈ ordinary q r) (T : Finset (Position q)) :
    indicator (requests root r f) T + indicator {face root f f} T =
      indicator ((block root f).powersetCard r) T := by
  have hf' : face root f f ∈ (block root f).powersetCard r := by
    rw [block,face,face,Finset.powersetCard_map]
    exact Finset.mem_map.mpr ⟨f,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,mem_ordinary.mp hf⟩,rfl⟩
  rw [requests_eq_boundary]
  by_cases eq : T = face root f f
  · subst T
    simp [indicator,hf']
  · simp [indicator,eq]

theorem negative_identity (hr : root ∈ ordinary q r) (T : Finset (Position q)) :
    indicator (negative (r:=r) root) T + indicator {fixed root} T =
      indicator ((block root root).powersetCard r) T :=
  split_boundary root root hr T

theorem indicator_union {I V : Type*} [DecidableEq I] [DecidableEq V] (H : Finset I)
    (F : I → Finset V) (sep : ∀ i ∈ H, ∀ j ∈ H, i ≠ j → Disjoint (F i) (F j)) (v : V) :
    (∑ i ∈ H, indicator (F i) v) = indicator (H.biUnion F) v := by
  classical
  by_cases h : v ∈ H.biUnion F
  · obtain ⟨i,hi,vi⟩ := Finset.mem_biUnion.mp h
    rw [Finset.sum_eq_single i]
    · simp [indicator,vi,h]
    · intro j hj ne
      exact ite_eq_right (fun vv => Finset.disjoint_left.mp (sep j hj i hi ne) vv vi)
    · exact fun hh => (hh hi).elim
  · rw [Finset.sum_eq_zero fun i hi => ?_]
    · simp [indicator,h]
    · exact ite_eq_right (fun hv => h (Finset.mem_biUnion.mpr ⟨i,hi,hv⟩))

/-- The positive copy is congruent to the original unit face modulo q-block boundaries. -/
theorem positive_identity (hr : root ∈ ordinary q r) (T : Finset (Position q)) :
    indicator (positive (r:=r) root) T - indicator {fixed root} T =
      (∑ f ∈ (ordinary q r).erase root, indicator ((block root f).powersetCard r) T) -
      indicator ((block root root).powersetCard r) T := by
  classical
  let H := (ordinary q r).erase root
  have dis (f) (hf : f ∈ H) (g) (hg : g ∈ H) (ne : f ≠ g) :=
    requests_disjoint root (Finset.mem_erase.mp hf).2 (Finset.mem_erase.mp hg).2 ne
  have req := indicator_union H (requests root r) dis T
  have attached (f) (hf : f ∈ H) := split_boundary root f (Finset.mem_erase.mp hf).2 T
  have sum := Finset.sum_congr rfl attached
  rw [Finset.sum_add_distrib] at sum
  have distinct (f) (_ : f ∈ H) (g) (_ : g ∈ H) (ne : f ≠ g) :
      Disjoint ({face root f f} : Finset _) {face root g g} := by
    simpa using (show face root f f ≠ face root g g from fun eq =>
      ne ((face_parts root f f).symm.trans ((congrArg (Finset.image Prod.fst) eq).trans (face_parts root g g))))
  have attach := indicator_union H (fun f => {face root f f}) distinct T
  have imageEq : H.biUnion (fun f => {face root f f}) = negative (r:=r) root := by
    ext t
    simp only [Finset.mem_biUnion,Finset.mem_singleton,negative,requests,Finset.mem_map,H]
    constructor
    · rintro ⟨f,hf,rfl⟩
      exact ⟨f,hf,(attachment root f).symm⟩
    · rintro ⟨f,hf,rfl⟩
      exact ⟨f,hf,(attachment root f).symm⟩
  rw [imageEq] at attach
  have neg := negative_identity root hr T
  change indicator (H.biUnion (requests root r)) T - _ = (∑ f ∈ H, _) - _
  omega

theorem copy_uses_private {T : Finset (Position q)}
    (ht : T ∈ negative (r:=r) root ∨ T ∈ positive (r:=r) root) (hr : root ∈ ordinary q r) :
    ∃ x ∈ T, x ∈ free root r ∧ x ∉ fixed root := by
  have mem : T ∈ required root r := by
    rcases ht with h|h
    · exact Finset.mem_biUnion.mpr ⟨root,hr,h⟩
    · obtain ⟨i,hi,ht⟩ := Finset.mem_biUnion.mp h
      exact Finset.mem_biUnion.mpr ⟨i,(Finset.mem_erase.mp hi).2,ht⟩
  obtain ⟨v,vt,vf⟩ := required_uses_free root mem
  exact ⟨v,vt,vf,fun vv => Finset.disjoint_left.mp (free_disjoint_fixed root r) vf vv⟩

end DesignThresholds.Template.Copies
