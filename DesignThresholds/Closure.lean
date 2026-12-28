module

public import DesignThresholds.InitialHoles

@[expose] public section

/-! The four closing rules of §8, including their priorities. Each
transition records exactly one explicit lower-set deletion. -/
noncomputable section
namespace DesignThresholds.Cascade
open Finset
open scoped Classical

abbrev LowerSet (n : ℕ) := Finset (Fin n)

/-- The retired and overloaded families have been fixed by the preceding
installation. The damaged faces are reevaluated at each intermediate state. -/
structure Closing (n h : ℕ) (V : Type := Fin n) where
  κ : ℝ
  χ : ℝ
  η : ℝ
  retired : Finset (Finset V)
  overloaded : Finset V→Prop
  damaged : Finset (Finset V)→Finset (Finset V)

namespace Closing
variable {n h : ℕ} {V : Type} [DecidableEq V] (D : Closing n h V)

/-- The levels below h implement the first rule from smallest rank upward.
The final three keys are retirement, overload and damage in priority order. -/
def triggered (R : Finset (Finset V)) (j : ℕ) (S : Finset V) : Prop :=
  (j=S.card ∧ S.card<h ∧ D.κ*n≤extensionLoad R S) ∨
  (j=h ∧ S.card=h ∧ D.χ*n<(degree D.retired S:ℝ)) ∨
  (j=h+1 ∧ D.overloaded S) ∨
  (j=h+2 ∧ S.card=h ∧ D.η*n<(degree (D.damaged R) S:ℝ))

def valid (R : Finset (Finset V)) (j : ℕ) (S : Finset V) : Prop :=
  S.card≤h ∧ Survives R S ∧ D.triggered R j S

def closed (R : Finset (Finset V)) : Prop := ∀ j S, ¬D.valid R j S

structure Step (R : Finset (Finset V)) (j : ℕ) (S : Finset V) : Prop where
  reason : D.valid R j S
  first : ∀ k T, D.valid R k T → j≤k

theorem choose_step {R : Finset (Finset V)} (openRule : ¬D.closed R) : ∃ j S, D.Step R j S := by
  have exist : ∃ j, ∃ S, D.valid R j S := by simpa [closed] using openRule
  obtain ⟨S,hs⟩ := Nat.find_spec exist
  exact ⟨_,S,hs,fun k T ht => Nat.find_min' exist (show ∃ S, D.valid R k S from ⟨T,ht⟩)⟩

theorem Step.new {R j S} (step : D.Step R j S) : S∉R := fun m => step.reason.2.1 S m (Subset.rfl)

/-- Even on a trigger caused by another cascade deletion, every immediate
parent of the new record was below its threshold before insertion. -/
theorem Step.parents {R j S} (step : D.Step R j S) {T} (sub : T⊆S) (size : T.card+1=S.card) :
    extensionLoad R T<D.κ*n := by
  have bound := step.reason.1
  have parent : Survives R T := fun A mem below => step.reason.2.1 A mem (below.trans sub)
  by_contra! high
  have before := step.first T.card T ⟨by omega,parent,Or.inl ⟨rfl,by omega,high⟩⟩
  rcases step.reason.2.2 with ⟨eq,_,_⟩|⟨eq,_,_⟩|⟨eq,_⟩|⟨eq,_,_⟩ <;> omega

theorem Step.damage_guard {R S} (step : D.Step R (h+2) S) {T : Finset V} (ridge : T.card=h)
    (live : Survives R T) : (degree D.retired T:ℝ)≤D.χ*n := by
  by_contra! high
  have prio := step.first h T ⟨ridge.le,live,Or.inr (Or.inl ⟨rfl,ridge,high⟩)⟩
  omega

theorem Step.damage_test {R S} (step : D.Step R (h+2) S) :
    S.card=h ∧ D.η*n<(degree (D.damaged R) S:ℝ) := by
  rcases step.reason.2.2 with ⟨eq,lt,_⟩|⟨eq,_,_⟩|⟨eq,_⟩|⟨_,rk,hit⟩
  all_goals first | omega | exact ⟨rk,hit⟩

/-- The chronological log keeps the reason for each deletion and the
intermediate state at which that reason was tested. -/
inductive Run : Finset (Finset V) → List (ℕ × Finset V) → Finset (Finset V) → Prop where
  | nil (R) : Run R [] R
  | cons {R j S log Z} : D.Step R j S → Run (insert S R) log Z → Run R ((j,S)::log) Z

theorem Run.records {R log Z} (run : D.Run R log Z) :
    Z=R∪(log.map Prod.snd).toFinset := by
  induction run with
  | nil => simp
  | cons step rest ih => rw [ih]; ext; simp

theorem Run.ranks {R log Z} (run : D.Run R log Z) : ∀ S∈log.map Prod.snd,S.card≤h := by
  induction run with
  | nil => simp
  | cons step rest ih => simpa using And.intro step.reason.1 ih

theorem Run.lower_run {R log Z} (run : D.Run R log Z) {initial cap}
    (pre : LowerRecordRun initial cap R) (limit : D.κ*n≤cap) : LowerRecordRun initial cap Z := by
  induction run with
  | nil => exact pre
  | cons step rest ih =>
    exact ih (.add _ pre (fun _ sub rank => (step.parents D sub rank).le.trans limit))

/-- Closure always terminates, even on a putative empty deletion. Proving
that this last possibility cannot occur belongs to the prefix count. -/
theorem close [Fintype V] (R : Finset (Finset V)) : ∃ log Z, D.Run R log Z ∧ D.closed Z := by
  classical
  by_cases done : D.closed R
  · exact ⟨[],R,.nil R,done⟩
  obtain ⟨j,S,step⟩ := D.choose_step done
  obtain ⟨log,Z,path,ok⟩ := close (insert S R)
  exact ⟨(j,S)::log,Z,.cons step path,ok⟩
termination_by Fintype.card (Finset V)-R.card
decreasing_by
  have out := step.new D
  have bound := card_le_univ (insert S R)
  rw [card_insert_of_notMem out] at bound ⊢
  omega

/-- A closed complex is ready for template repair and for the next
attempt, subject to the still-live empty set. -/
theorem after_closure {R : Finset (Finset V)} (done : D.closed R) (S : Finset V)
    (rank:S.card≤h) (live:Survives R S) :
    (S.card<h → extensionLoad R S<D.κ*n) ∧ ¬D.overloaded S ∧
    (S.card=h → (degree D.retired S:ℝ)≤D.χ*n ∧ (degree (D.damaged R) S:ℝ)≤D.η*n) := by
  refine ⟨fun lt => lt_of_not_ge (fun high => done _ S ⟨rank,live,Or.inl ⟨rfl,lt,high⟩⟩),
    fun over => done (h+1) S ⟨rank,live,Or.inr (Or.inr (Or.inl ⟨rfl,over⟩))⟩,?_⟩
  intro eq
  exact ⟨le_of_not_gt (fun hi => done h S ⟨rank,live,Or.inr (Or.inl ⟨rfl,eq,hi⟩)⟩),
    le_of_not_gt (fun hi => done (h+2) S ⟨rank,live,Or.inr (Or.inr (Or.inr ⟨rfl,eq,hi⟩))⟩)⟩

end Closing
end DesignThresholds.Cascade
