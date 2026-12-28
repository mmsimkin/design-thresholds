module

public import DesignThresholds.ClosingDamage

@[expose] public section

/-! Carry the cascade certificate and the historical damage observations
through consecutive adaptive batches and through a putative empty deletion. -/
noncomputable section
namespace DesignThresholds.Cascade
open Finset
open scoped Classical

theorem Prefix.enlarge {V : Type*} [DecidableEq V] {r : ℕ} {n : ℝ} {cost ex ex' B}
    (path : Prefix (V:=V) r n cost ex B) (sub : ∀ j,ex j⊆ex' j) : Prefix r n cost ex' B := by
  induction path with
  | start => exact .start
  | retire _ sz ih => exact .retire ih sz
  | other _ rank sz charge ih => exact .other ih rank sz (sub _ charge)
  | triggered _ rank sz test ih => exact .triggered ih rank sz test

end DesignThresholds.Cascade
namespace DesignThresholds.ReservePattern.OrdinaryDamage
open Cascade Finset
open scoped Classical
variable {q h n : ℕ} {D : OrdinaryDamage q h n} {κ χ η : ℝ}

def exceptions (initial : Finset (LowerSet n)) (over : LowerSet n→Prop)
    (events : List (D.Observation κ χ η)) (j : ℕ) :=
  ((initial∪(ordinary n j).filter over)∪(events.map Observation.ridge).toFinset).filter (fun S => S.card=j)

structure Archive (D : OrdinaryDamage q h n) (κ χ η : ℝ)
    (initial R T : Finset (LowerSet n)) (over : LowerSet n→Prop) where
  events : List (D.Observation κ χ η)
  ordered : events.Pairwise (fun a b => a.records⊆b.records)
  bounded : ∀ o∈events,o.records⊆R
  ranks : ∀ S∈R,S.card≤h
  lower : LowerRecordRun initial (κ*n) R
  cascade : Prefix (h+1) n (fun j => if j=h then χ else κ) (exceptions initial over events) (levels h R T)

namespace Archive
variable {initial R T : Finset (LowerSet n)} {over : LowerSet n→Prop}

/-- Initialize the persistent records with precisely the original minimal holes. -/
def start (D : OrdinaryDamage q h n) (κ χ η : ℝ) (initial : Finset (LowerSet n)) (over : LowerSet n→Prop)
    (ranks : ∀ S∈initial,S.card≤h) : Archive D κ χ η initial initial ∅ over :=
  ⟨[],by simp,by simp,ranks,.start,initial_prefix _ _ ranks (fun S hs =>
    mem_filter.mpr ⟨mem_union_left _ (mem_union_left _ hs),rfl⟩)⟩

/-- Advance an installation's history before applying the next batch.
Overload can grow and all new retirements enter the top level immediately. -/
def next (a : Archive D κ χ η initial R T over) (added : Finset (LowerSet n))
    (rank : ∀ f∈added,f.card=h+1) (over' : LowerSet n→Prop) (larger : ∀ S,over S → over' S) :
    Archive D κ χ η initial R (T∪added) over' where
  events := a.events
  ordered := a.ordered
  bounded := a.bounded
  ranks := a.ranks
  lower := a.lower
  cascade := retire_batch _ R T added (a.cascade.enlarge (fun j => by
    apply filter_subset_filter
    intro S hs
    rcases mem_union.mp hs with left|hist
    · rcases mem_union.mp left with orig|overS
      · exact mem_union_left _ (mem_union_left _ orig)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp overS).1,larger S (mem_filter.mp overS).2⟩))
    · exact mem_union_right _ hist)) rank

/-- Append an observation only when the priority procedure used the damage
rule, before adding its ridge to the lower records. -/
theorem step (a : Archive D κ χ η initial R T over) {j : ℕ} {S : LowerSet n}
    (pick : (D.rule T over κ χ η).Step R j S) :
    Nonempty (Archive D κ χ η initial (insert S R) T over) := by
  let rule := D.rule T over κ χ η
  let L := a.events
  let after := insert S R
  have lower : LowerRecordRun initial (κ*n) after :=
    .add _ a.lower (fun _ sub rank => (pick.parents _ sub rank).le)
  let more := fun (e : List (D.Observation κ χ η)) => exceptions initial over e
  have lift (e : List (D.Observation κ χ η)) (inc : ∀ v∈L,v∈e) :
      Prefix (h+1) n (fun i => if i=h then χ else κ) (more e) (levels h R T) := by
    apply a.cascade.enlarge
    intro k
    apply filter_subset_filter
    apply union_subset_union_right
    intro S hs
    obtain ⟨o,ho,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨o,inc o ho,eq⟩)
  have sizes : ∀ B∈after,B.card≤h := by
    intro B hb
    exact (mem_insert.mp hb).elim (fun eq => eq.symm ▸ pick.reason.1) (a.ranks B)
  have prepend (e : List (D.Observation κ χ η)) (inc : ∀ v∈L,v∈e)
      (ord : e.Pairwise (fun t u => t.records⊆u.records)) (prior : ∀ o∈e,o.records⊆R)
      (pay : j=h+2 → S∈(e.map Observation.ridge).toFinset) :
      Nonempty (Archive D κ χ η initial after T over) := by
    refine ⟨⟨e,ord,fun o ho => (prior o ho).trans (subset_insert ..),sizes,lower,?_⟩⟩
    apply Closing.Run.cascade_prefix rule (.cons pick (.nil _)) (more e) (lift e inc)
    · intro B hit
      have eq : (h+1,B)=(j,S) := List.mem_singleton.mp hit
      have js := (congrArg Prod.fst eq).symm
      obtain rfl : B=S := congrArg Prod.snd eq
      have heavy : over B := by
        obtain ⟨_,_,reason⟩ := pick.reason
        rcases reason with ⟨e1,l,_⟩|⟨e1,_,_⟩|⟨_,yes⟩|⟨e1,_,_⟩ <;> first | exact yes | change j=h+1 at js; omega
      exact mem_filter.mpr ⟨mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_ordinary.mpr rfl,heavy⟩)),rfl⟩
    · intro B hit
      have eq : (h+2,B)=(j,S) := List.mem_singleton.mp hit
      obtain rfl : B=S := congrArg Prod.snd eq
      exact mem_filter.mpr ⟨mem_union_right _ (pay (congrArg Prod.fst eq).symm),rfl⟩
  by_cases used : j=h+2
  · subst j
    let last := D.observe pick
    apply prepend (L++[last]) (fun o ho => List.mem_append_left _ ho)
    · exact List.pairwise_append.mpr ⟨a.ordered,by simp,fun v hv u hu =>
        (List.mem_singleton.mp hu) ▸ a.bounded v hv⟩
    · intro o ho
      obtain old|new := List.mem_append.mp ho
      · exact a.bounded o old
      · obtain rfl := List.mem_singleton.mp new
        exact Subset.rfl
    · intro _
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨last,List.mem_append_right _ (by simp),rfl⟩)
  · exact prepend L (fun _ m => m) a.ordered a.bounded (fun hit => (used hit).elim)

theorem batch (a : Archive D κ χ η initial R T over) {log Z}
    (run : (D.rule T over κ χ η).Run R log Z) : Nonempty (Archive D κ χ η initial Z T over) := by
  induction run with
  | nil => exact ⟨a⟩
  | cons pick _ ih => exact ih (a.step pick).some

end Archive
end DesignThresholds.ReservePattern.OrdinaryDamage
