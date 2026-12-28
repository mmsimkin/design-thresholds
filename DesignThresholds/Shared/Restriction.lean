module

public import DesignThresholds.Shared.Extraction

@[expose] public section

/-! A deterministic family restriction for Lemma 6, §5.

A word displays its unprocessed and optional symbols as a set of edges. The processed
slots and the global deletion set distinguish optional symbols, deletions and stars.
Each transition groups words by the entire set of other entries. The rule allows any
group classification with the required retained witnesses; the size and mass tests
selecting a classification in the random experiment are separate. -/

namespace DesignThresholds.Shared.Restriction

variable {E I V : Type*} [DecidableEq E] [DecidableEq I]

inductive GroupAction where
  | reject
  | star
  | optional

/-- A deletion chooses one edge for the entire family. All other actions are per group. -/
inductive Operation (E : Type*) where
  | delete (e : E)
  | groups (classify : Finset E → GroupAction)

def Operation.deletions (op : Operation E) (Q : Finset E) : Finset E :=
  match op with
  | .delete e => insert e Q
  | .groups _ => Q

/-- All entries of the common part of a group are at other slots. -/
def OffSlot (slot : E → I) (i : I) (T : Finset E) : Prop :=
  ∀ e ∈ T, slot e ≠ i

/-- The words output at a fresh slot. A rejected group has no constructor. An optional
group may use the displayed symbol itself as its retained witness. -/
inductive Output (slot : E → I) (i : I) (R : Finset E) (W : Finset (Finset E)) :
    Operation E → Finset E → Prop where
  | delete {T e} (off : OffSlot slot i T) (atSlot : slot e = i) (parent : insert e T ∈ W) :
      Output slot i R W (.delete e) T
  | star {T f g} (action : g T = .star) (off : OffSlot slot i T) (atSlot : slot f = i)
      (hit : f ∈ R) (parent : insert f T ∈ W) : Output slot i R W (.groups g) T
  | optional {T e f g} (action : g T = .optional) (off : OffSlot slot i T)
      (atSlot : slot e = i) (parent : insert e T ∈ W) (otherSlot : slot f = i)
      (hit : f ∈ R) (other : insert f T ∈ W) : Output slot i R W (.groups g) (insert e T)

/-- Starting from the original family, repeatedly take exactly the outputs of one
operation. The same processed set and deletion set apply to every surviving word. -/
inductive Run (slot : E → I) (R : Finset E) (original : Finset (Finset E)) :
    Finset I → Finset E → Finset (Finset E) → Prop where
  | start : Run slot R original ∅ ∅ original
  | step {O Q W i W'} (prev : Run slot R original O Q W) (fresh : i ∉ O) (op : Operation E)
      (outputs : ∀ P, P ∈ W' ↔ Output slot i R W op P) :
      Run slot R original (insert i O) (op.deletions Q) W'

/-- An original word keeps all fixed symbols and uses retained edges everywhere else. -/
def Completion (original : Finset (Finset E)) (R fixed : Finset E) : Prop :=
  ∃ M ∈ original, fixed ⊆ M ∧ M ⊆ fixed ∪ R

private theorem forget_hit {original : Finset (Finset E)} {R fixed : Finset E} {f : E}
    (h : Completion original R (insert f fixed)) (hf : f ∈ R) : Completion original R fixed := by
  obtain ⟨M, hM, hfix, hsub⟩ := h
  refine ⟨M, hM, fun _ he => hfix (Finset.mem_insert_of_mem he), ?_⟩
  intro e he
  rcases Finset.mem_union.mp (hsub he) with he' | hr
  · rcases Finset.mem_insert.mp he' with rfl | ha
    · exact Finset.mem_union_right _ hf
    · exact Finset.mem_union_left _ ha
  · exact Finset.mem_union_right _ hr

/-- Only previously processed visible positions can be activated. -/
def WordInvariant (slot : E → I) (original : Finset (Finset E)) (R : Finset E)
    (O : Finset I) (Q P : Finset E) : Prop :=
  Disjoint Q P ∧ ∀ S ⊆ P, (∀ e ∈ S, slot e ∈ O) → Completion original R (Q ∪ (P \ S))

private theorem parent_completion {slot : E → I} {original : Finset (Finset E)}
    {R Q T S : Finset E} {O : Finset I} {i : I} {e : E}
    (inv : WordInvariant slot original R O Q (insert e T)) (off : OffSlot slot i T)
    (atSlot : slot e = i) (proc : ∀ x ∈ S, slot x ∈ insert i O) :
    Completion original R (insert e (Q ∪ (T \ S))) := by
  have h := inv.2 (S ∩ T) (fun x hx => Finset.mem_insert_of_mem (Finset.mem_inter.mp hx).2) (by
    intro x hx
    obtain ⟨hs, ht⟩ := Finset.mem_inter.mp hx
    exact (Finset.mem_insert.mp (proc x hs)).resolve_left (off x ht))
  have he : e ∉ T := fun ht => off e ht atSlot
  have heq : Q ∪ (insert e T \ (S ∩ T)) = insert e (Q ∪ (T \ S)) := by
    ext x
    by_cases hx : x = e
    · subst x
      simp [he]
    · simp [Finset.mem_sdiff, hx]
      tauto
  rwa [heq] at h

private theorem output_invariant {slot : E → I} {original W : Finset (Finset E)}
    {R Q P : Finset E} {O : Finset I} {i : I} {op : Operation E}
    (inv : ∀ P ∈ W, WordInvariant slot original R O Q P)
    (h : Output slot i R W op P) :
    WordInvariant slot original R (insert i O) (op.deletions Q) P := by
  cases h with
  | @delete T e off atSlot parent =>
    refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
    · intro x hx ht
      rcases Finset.mem_insert.mp hx with rfl | hq
      · exact off _ ht atSlot
      · exact Finset.disjoint_left.mp (inv _ parent).1 hq (Finset.mem_insert_of_mem ht)
    · intro S _ proc
      simpa [Operation.deletions] using parent_completion (inv _ parent) off atSlot proc
  | star _ off atSlot hit parent =>
    refine ⟨Finset.disjoint_left.mpr (fun {_} hq ht =>
      Finset.disjoint_left.mp (inv _ parent).1 hq (Finset.mem_insert_of_mem ht)), ?_⟩
    intro S _ proc
    exact forget_hit (parent_completion (inv _ parent) off atSlot proc) hit
  | @optional T e f g _ off atSlot parent otherSlot hit other =>
    refine ⟨(inv _ parent).1, ?_⟩
    intro S _ proc
    change Completion original R (Q ∪ (insert e T \ S))
    by_cases he : e ∈ S
    · have heq : insert e T \ S = T \ S := by
        ext x
        by_cases hx : x = e <;> simp_all [Finset.mem_sdiff]
      rw [heq]
      exact forget_hit (parent_completion (inv _ other) off otherSlot proc) hit
    · have heq : Q ∪ (insert e T \ S) = insert e (Q ∪ (T \ S)) := by
        ext x
        by_cases hx : x = e <;> simp_all [Finset.mem_sdiff]
      rw [heq]
      exact parent_completion (inv _ parent) off atSlot proc

/-- Family restriction preserves provenance and global deletion disjointness. -/
theorem Run.invariant {slot : E → I} {original W : Finset (Finset E)}
    {R Q : Finset E} {O : Finset I} (run : Run slot R original O Q W) :
    ∀ P ∈ W, WordInvariant slot original R O Q P := by
  induction run with
  | start =>
    intro P hP
    refine ⟨Finset.disjoint_empty_left _, ?_⟩
    intro S _ proc
    have hempty : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
      Finset.notMem_empty _ (proc x hx)
    subst S
    simp only [Finset.sdiff_empty, Finset.empty_union]
    exact ⟨P, hP, Finset.Subset.rfl, Finset.subset_union_left⟩
  | step _ _ _ outputs ih =>
    intro P hP
    exact output_invariant ih ((outputs P).mp hP)

/-- Distinct visible edges occupy distinct slots throughout, provided the input words
have this property. -/
theorem Run.uniqueSlots {slot : E → I} {original W : Finset (Finset E)}
    {R Q : Finset E} {O : Finset I} (run : Run slot R original O Q W)
    (initial : ∀ M ∈ original, Set.InjOn slot (M : Set E)) :
    ∀ P ∈ W, Set.InjOn slot (P : Set E) := by
  induction run with
  | start => exact initial
  | step _ _ _ outputs ih =>
    intro P hP
    cases (outputs P).mp hP with
    | delete _ _ parent | star _ _ _ _ parent =>
      exact (ih _ parent).mono (fun _ hx => Finset.mem_insert_of_mem hx)
    | optional _ _ _ parent _ _ _ => exact ih _ parent

variable [DecidableEq V]

/-- Once all visible edges are processed, the run supplies the terminal invariant
from the original matching and common coverage assumptions. -/
theorem Run.terminal {slot : E → I} {original W : Finset (Finset E)} {R Q P : Finset E}
    {O : Finset I} (run : Run slot R original O Q W) {bd : E → Finset V} {J : Finset V}
    (initial : ∀ M ∈ original, Matching bd M ∧ covered bd M = J)
    (word : P ∈ W) (done : ∀ e ∈ P, slot e ∈ O) : Terminal bd J R Q P := by
  intro S hs
  obtain ⟨M, hm, incl, rest⟩ := (run.invariant _ word).2 S hs (fun e he => done e (hs he))
  refine ⟨M, (initial M hm).1, (initial M hm).2, incl, ?_⟩
  intro e he
  obtain ⟨heM, hefixed⟩ := Finset.mem_sdiff.mp he
  exact (Finset.mem_union.mp (rest heM)).resolve_left hefixed

theorem Run.activates {slot : E → I} {original W : Finset (Finset E)} {R Q P : Finset E}
    {O : Finset I} (run : Run slot R original O Q W) {bd : E → Finset V} {J : Finset V}
    (initial : ∀ M ∈ original, Matching bd M ∧ covered bd M = J)
    (word : P ∈ W) (done : ∀ e ∈ P, slot e ∈ O) :
    Activates bd R P (J \ covered bd (Q ∪ P)) :=
  extract bd (run.terminal initial word done) (run.invariant P word).1

/-- A one-slot nonempty family can always take its global deletion step, even with
no retained edges. Its single output has no visible symbols. -/
theorem delete_singleton (slot : E → I) (R : Finset E) (e : E) :
    Run slot R {{e}} {slot e} {e} {∅} := by
  apply Run.step Run.start (Finset.notMem_empty _) (.delete e)
  intro P
  constructor
  · intro hp
    have hP : P = ∅ := Finset.mem_singleton.mp hp
    subst P
    exact Output.delete (by simp [OffSlot]) rfl (by simp)
  · intro h
    cases h with
    | delete off _ parent =>
      have eq : insert e P = {e} := Finset.mem_singleton.mp parent
      apply Finset.mem_singleton.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have mem : x ∈ insert e P := Finset.mem_insert_of_mem hx
      rw [eq] at mem
      exact off x hx (congrArg slot (Finset.mem_singleton.mp mem))

end DesignThresholds.Shared.Restriction
