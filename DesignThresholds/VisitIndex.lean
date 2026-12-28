module

public import DesignThresholds.InstallRegister
public import Mathlib.Data.List.GetD

@[expose] public section

/-! Persistently bind an installation ID to the chronological position in the
role-request history; cancellation only filters the currently live IDs. -/
noncomputable section
open Classical Finset
namespace DesignThresholds.Template.TopPlacement.Register
variable {n : ℕ} {V : Type} [DecidableEq V] {W : Type*}

/-- The chronological successful-visit sequence and its ticket map. -/
structure Indexed (R : Register n (ℕ × W) V) (visits : List W) : Prop where
  history : ∀ i∈R.attempts, ∀ j w, R.outcome i=some (j,w) → visits[j]?=some w
  unique : ∀ i∈R.attempts, ∀ i'∈R.attempts, ∀ j w w', R.outcome i=some (j,w) →
    R.outcome i'=some (j,w') → i=i'

omit [DecidableEq V] in
theorem indexed_empty : Indexed (empty : Register n (ℕ × W) V) [] :=
  ⟨by simp [empty],by simp [empty]⟩

/-- A failure appends no role request. A success receives the end index of
the old history and the witness is appended there. -/
theorem indexed_record {R : Register n (ℕ × W) V} {visits : List W} (old : Indexed R visits)
    {i : GenerationOn V} (fresh : i∉R.attempts) (result : Option W) (face : Finset V) :
    Indexed (R.record i (result.map (fun w => (visits.length,w))) face)
      (visits ++ result.toList) := by
  have appended {j : ℕ} {w : W} (hit : visits[j]?=some w) :
      (visits++result.toList)[j]?=some w := by
    have lt := (List.getElem?_eq_some_iff.mp hit).1
    rw [List.getElem?_append_left lt,hit]
  constructor
  · intro a ha j w entry
    rcases mem_insert.mp ha with rfl|prior
    · simp only [record,Function.update_self] at entry
      cases result with
      | none => simp at entry
      | some w' =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj entry)
        simp
    · have ne : a≠i := fun eq => fresh (eq ▸ prior)
      rw [old_witness _ _ _ ne] at entry
      exact appended (old.history a prior j w entry)
  · intro a ha a' ha' j w w' hit hit'
    have split (a : GenerationOn V) (ha : a∈insert i R.attempts) (w : W)
        (hit : (R.record i (result.map (fun w => (visits.length,w))) face).outcome a=some (j,w)) :
        (a=i ∧ j=visits.length) ∨ (a∈R.attempts ∧ R.outcome a=some (j,w) ∧ j<visits.length) := by
      rcases mem_insert.mp ha with rfl|prior
      · simp only [record,Function.update_self] at hit
        cases result with
        | none => simp at hit
        | some w' => exact Or.inl ⟨rfl,(congrArg Prod.fst (Option.some.inj hit)).symm⟩
      · have ne : a ≠ i := fun eq => fresh (eq ▸ prior)
        rw [old_witness _ _ _ ne] at hit
        exact Or.inr ⟨prior,hit,(List.getElem?_eq_some_iff.mp (old.history a prior j w hit)).1⟩
    rcases split a ha w hit with ⟨rfl,eq⟩|⟨prior,oldA,lt⟩ <;>
      rcases split a' ha' w' hit' with ⟨rfl,eq'⟩|⟨prior',oldB,lt'⟩
    · rfl
    · omega
    · omega
    · exact old.unique a prior a' prior' j w w' oldA oldB

/-- The selected current installed generations embed in the persistent list
of visits. The value at each resulting index is its original witness. -/
theorem visit_embedding {R : Register n (ℕ × W) V} {visits : List W} (idx : Indexed R visits)
    (active selected : Finset (GenerationOn V)) (installed : selected ⊆ R.installed active) :
    ∃ pos : ↥selected ↪ Fin visits.length, ∀ i : selected,
      R.outcome i=some ((pos i).val,visits[pos i]) := by
  have got (i : selected) : ∃ j w, R.outcome i=some (j,w) := by
    have live := (mem_filter.mp (installed i.property)).2.2
    cases e : R.outcome i with
    | none => simp [e] at live
    | some val => exact ⟨val.1,val.2,rfl⟩
  choose j w hit using got
  have past (i : selected) := idx.history i (mem_filter.mp (installed i.property)).2.1 (j i) (w i) (hit i)
  have size (i : selected) := (List.getElem?_eq_some_iff.mp (past i)).1
  let f (i : selected) : Fin visits.length := ⟨j i,size i⟩
  have inj : Function.Injective f := by
    intro i l h
    have eq : j i=j l := congrArg Fin.val h
    apply Subtype.ext
    exact idx.unique i (mem_filter.mp (installed i.property)).2.1 l (mem_filter.mp (installed l.property)).2.1
      (j i) (w i) (w l) (hit i) (eq ▸ hit l)
  refine ⟨⟨f,inj⟩,?_⟩
  intro i
  change R.outcome i=some (j i,visits[j i]'(size i))
  rw [(List.getElem?_eq_some_iff.mp (past i)).choose_spec]
  exact hit i

end DesignThresholds.Template.TopPlacement.Register
