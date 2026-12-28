module

public import DesignThresholds.TensorBox
public import DesignThresholds.TowerCycles

@[expose] public section

/-! Short local integral relations for the admissible tensor box matrix.
An edge slot carries a graph cycle. A singleton slot can be replaced by an
edge and its two endpoint units whenever that singleton pattern is admissible. -/

noncomputable section
namespace DesignThresholds.PartiteBox.Tensor
open Finset Matrix
open scoped Classical
variable {ι V E J : Type*} [Fintype ι]

omit [Fintype ι] in
theorem Admissible.mono {earlier : Finset (Finset ι)} {S T : Finset ι}
    (h : Admissible earlier S) (inc : S ⊆ T) : Admissible earlier T :=
  fun j hj sub => h j hj (inc.trans sub)

theorem axes_edge (c : ι → E ⊕ V) (i : ι) (e : E) :
    axes (Function.update c i (.inl e)) = insert i (axes c) := by
  ext j
  by_cases h : j=i <;> simp [axes,h,Function.update_of_ne]

theorem axes_vertex (c : ι → E ⊕ V) (i : ι) (u : V) :
    axes (Function.update c i (.inr u)) = (axes c).erase i := by
  ext j
  by_cases h : j=i <;> simp [axes,h,Function.update_of_ne]

namespace Relations

abbrev EdgeSlot (V E : Type*) {ι : Type*} [Fintype ι] (earlier : Finset (Finset ι)) :=
  {s : ι × (ι → E ⊕ V) // Admissible earlier (insert s.1 (axes s.2))}

abbrev VertexSlot (V E : Type*) {ι : Type*} [Fintype ι] (earlier : Finset (Finset ι)) :=
  {s : ι × (ι → E ⊕ V) // Admissible earlier ((axes s.2).erase s.1)}

abbrev Index (V E J : Type*) {ι : Type*} [Fintype ι] (earlier : Finset (Finset ι)) :=
  (EdgeSlot V E earlier × J) ⊕ (VertexSlot V E earlier × E)

variable {earlier : Finset (Finset ι)}

def edgeAt (s : EdgeSlot V E earlier) : E ↪ Column V E earlier where
  toFun e := ⟨Function.update s.val.2 s.val.1 (.inl e), by rw [axes_edge]; exact s.property⟩
  inj' _ _ h := Sum.inl.inj (Function.update_injective s.val.2 s.val.1 (congrArg Subtype.val h))

def widen (s : VertexSlot V E earlier) : EdgeSlot V E earlier :=
  ⟨s.val, s.property.mono ((erase_subset ..).trans (subset_insert ..))⟩

def vertexAt (s : VertexSlot V E earlier) (v : V) : Column V E earlier :=
  ⟨Function.update s.val.2 s.val.1 (.inr v), by rw [axes_vertex]; exact s.property⟩

private theorem edge_ne (s : VertexSlot V E earlier) (e : E) (v : V) :
    edgeAt (widen s) e ≠ vertexAt s v := fun eq => by
  have h := Function.update_injective s.val.2 s.val.1 (congrArg Subtype.val eq)
  contradiction

variable [Fintype E] [Fintype J] {ends : E → V × V} {b : ℕ}

/-- Columns of the two local relation types, with all other coordinates fixed. -/
def relation (cycles : Tower.CycleFamily ends J b) :
    Matrix (Column V E earlier) (Index V E J earlier) ℤ := fun c j => match j with
  | .inl (s,t) => ∑ e, if edgeAt s e = c then cycles.entry e t else 0
  | .inr (s,e) => (if edgeAt (widen s) e = c then 1 else 0) -
      (if vertexAt s (ends e).2 = c then 1 else 0) + (if vertexAt s (ends e).1 = c then 1 else 0)

private theorem cycle_value (cycles : Tower.CycleFamily ends J b) (s : EdgeSlot V E earlier)
    (t : J) (e : E) : relation cycles (edgeAt s e) (.inl (s,t)) = cycles.entry e t := by
  simp [relation]

private theorem cycle_zero (cycles : Tower.CycleFamily ends J b) (s : EdgeSlot V E earlier)
    (t : J) (c : Column V E earlier) (miss : ∀ e, edgeAt s e ≠ c) :
    relation cycles c (.inl (s,t)) = 0 := by simp [relation, miss]

theorem unit (cycles : Tower.CycleFamily ends J b) (c : Column V E earlier)
    (j : Index V E J earlier) : |relation cycles c j| ≤ 1 := by
  rcases j with ⟨s,t⟩ | ⟨s,e⟩
  · by_cases h : ∃ e, edgeAt s e = c
    · obtain ⟨e,rfl⟩ := h
      rw [cycle_value]
      exact cycles.unit e t
    · rw [cycle_zero _ _ _ _ (not_exists.mp h)]; norm_num
  · by_cases first : edgeAt (widen s) e = c
    · subst c
      simp [relation,(edge_ne s e _).symm]
    · simp only [relation, ite_eq_right first]
      split_ifs <;> norm_num

theorem support [Fintype V] (cycles : Tower.CycleFamily ends J b) (j : Index V E J earlier) :
    (univ.filter (fun c => relation cycles c j ≠ 0)).card ≤ max b 3 := by
  rcases j with ⟨s,t⟩ | ⟨s,e⟩
  · let live := univ.filter (fun e => cycles.entry e t ≠ 0)
    have sub : univ.filter (fun c => relation cycles c (.inl (s,t)) ≠ 0) ⊆ live.map (edgeAt s) := by
      intro c hc
      by_cases h : ∃ e, edgeAt s e = c
      · obtain ⟨e,rfl⟩ := h
        exact mem_map.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,by simpa only [cycle_value] using (mem_filter.mp hc).2⟩,rfl⟩
      · exact ((mem_filter.mp hc).2 (cycle_zero _ _ _ _ (not_exists.mp h))).elim
    exact (card_le_card sub).trans (by rw [card_map]; exact (cycles.support t).trans (le_max_left ..))
  · let cols : Finset (Column V E earlier) := {edgeAt (widen s) e, vertexAt s (ends e).2, vertexAt s (ends e).1}
    have sub : univ.filter (fun c => relation cycles c (.inr (s,e)) ≠ 0) ⊆ cols := by
      intro c hc
      by_contra out
      simp only [cols,mem_insert,mem_singleton,not_or] at out
      exact (mem_filter.mp hc).2 (by simp [relation, Ne.symm out.1, Ne.symm out.2.1, Ne.symm out.2.2])
    apply (card_le_card sub).trans
    apply le_trans _ (le_max_right ..)
    dsimp only [cols]
    grw [card_insert_le,card_insert_le]
    simp

omit [Fintype E] in
private theorem factor (ends : E → V × V) (x : ι → V) (s : ι × (ι → E ⊕ V)) (w : E ⊕ V) :
    ∏ j, entry ends (x j) (Function.update s.2 s.1 w j) =
      (∏ j ∈ univ.erase s.1, entry ends (x j) (s.2 j)) * entry ends (x s.1) w := by
  rw [← mul_prod_erase univ (fun j => entry ends (x j) (Function.update s.2 s.1 w j)) (mem_univ s.1),
    Function.update_self, mul_comm]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

/-- Every listed relation annihilates the actual integer box matrix. -/
theorem kernel [Fintype V] (cycles : Tower.CycleFamily ends J b) :
    matrix ends earlier * relation (earlier := earlier) cycles = 0 := by
  ext x j
  rcases j with ⟨s,t⟩ | ⟨s,e⟩
  · rw [Matrix.mul_apply]
    simp only [relation,mul_sum,mul_ite,mul_zero]
    rw [sum_comm]
    simp only [Fintype.sum_ite_eq]
    change (∑ e, (∏ j, entry ends (x j) (Function.update s.val.2 s.val.1 (.inl e) j)) * cycles.entry e t) = 0
    simp_rw [factor ends x s.val, mul_assoc, ← mul_sum]
    apply mul_eq_zero_of_right
    have circ := cycles.cycle t (fun v => if v = x s.val.1 then (1:ℝ) else 0)
    have h : ∑ e, (cycles.entry e t:ℝ) * (entry ends (x s.val.1) (.inl e) : ℝ) = 0 := by
      simpa only [entry,Int.cast_sub,Int.cast_ite,Int.cast_one,Int.cast_zero] using circ
    rw [show (∑ e, entry ends (x s.val.1) (.inl e) * cycles.entry e t) =
      ∑ e, cycles.entry e t * entry ends (x s.val.1) (.inl e) from sum_congr rfl fun _ _ => mul_comm ..]
    exact_mod_cast h
  · rw [Matrix.mul_apply]
    simp only [relation,mul_add,mul_sub,mul_ite,mul_one,mul_zero,sum_add_distrib,sum_sub_distrib,
      Fintype.sum_ite_eq]
    change (∏ j, entry ends (x j) (Function.update s.val.2 s.val.1 (.inl e) j)) -
      (∏ j, entry ends (x j) (Function.update s.val.2 s.val.1 (.inr (ends e).2) j)) +
      (∏ j, entry ends (x j) (Function.update s.val.2 s.val.1 (.inr (ends e).1) j)) = 0
    simp_rw [factor ends x s.val]
    simp only [entry]
    ring

end Relations
end DesignThresholds.PartiteBox.Tensor
