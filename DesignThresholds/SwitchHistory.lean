module

public import DesignThresholds.SwitchAvailability
public import DesignThresholds.ServiceTrace

@[expose] public section

/-! Actual adaptive role states and the persistent face and support records from §6. -/
noncomputable section
namespace DesignThresholds.Switch
open Finset Shared
open scoped Classical
variable {q r n : ℕ} {A : Type*} [DecidableEq A] [Zero A] [Fintype A]

/-- One injective installation of the switch, retained in the history after cancellation. -/
structure Visit (q : ℕ) (A : Type*) [DecidableEq A] [Zero A] (n : ℕ) (V : Type := Fin n) where
  g : Fin q ↪ V
  f : Fresh q A→V
  injective : Function.Injective (place g f)

def Visit.faces {V : Type} [DecidableEq V] (u : Visit q A n V) (r : ℕ) := (freshFaces q r A).image (fun e => e.image (place u.g u.f))
def Visit.block {V : Type} [DecidableEq V] (u : Visit q A n V) {sw : Pattern q r A} (i : Role sw) := (roleBlock i).image (place u.g u.f)

def requests (sw : Pattern q r A) (L : List (Visit q A n)) (i : Role sw) := (L.map (fun u => u.block i)).toFinset

variable {sw : Pattern q r A}
variable {host : Finset (Finset (Fin n))} {H : Finset (Role sw × Finset (Fin n))} {N : ℕ} {D ν C : ℝ}

abbrev RoleDraw (sw : Pattern q r A) (host : Finset (Finset (Fin n))) (H : Finset (Role sw × Finset (Fin n)))
    (N : ℕ) (D ν C : ℝ) := Prepared univ (powersetCard r) host H N D ν C

/-- The same history on any physical host, including a partite ground. -/
abbrev PhysicalHistory {V : Type} [DecidableEq V] {physical : Finset (Finset V)}
    {samples : Finset (Role sw × Finset V)} (p : Prepared univ (powersetCard r) physical samples N D ν C) (n : ℕ) :=
  ServiceTrace p (fun v : Visit q A n V=>v.faces r) (fun v i=>v.block i)

abbrev RoleHistory (p : RoleDraw sw host H N D ν C) :=
  ServiceTrace p (fun v : Visit q A n=>v.faces r) (fun v i=>v.block i)

namespace RoleHistory
variable {p : RoleDraw sw host H N D ν C}

def start (p : RoleDraw sw host H N D ν C) : RoleHistory p :=
  ServiceTrace.start p _ _

def used (s : RoleHistory p) := univ.biUnion p.K ∪ s.visits.toFinset.biUnion (Visit.faces · r)
def lost (s : RoleHistory p) := lostRoles sw host (fun i => Pruning.support (s.current i))

/-- New installations choose one request in every role and keep all
previous requests. Cancellations can discard a ticket without changing s. -/
theorem install (s : RoleHistory p) (u : Visit q A n) (pool : Finset (Fresh q A→Fin n))
    (eligible : u.f∈available sw u.g pool s.used (fun i => Pruning.support (s.current i))) :
    ∃ t : RoleHistory p,t.visits=s.visits++[u] ∧ (∀ i,t.current i⊆s.current i) ∧ s.used⊆t.used ∧ s.lost⊆t.lost := by
  obtain ⟨_,outside,can⟩ := mem_filter.mp eligible
  apply ServiceTrace.install s u _ can
  apply disjoint_left.mpr
  intro F hF
  obtain ⟨e,he,rfl⟩ := mem_image.mp hF
  exact outside e he

/-- The accumulated records obey the finite global bounds, even when
all earlier installations were cancelled. -/
theorem global (s : RoleHistory p) (hD : 0≤D) (hC : 0≤C) :
    (s.used.card:ℝ) ≤ ν*N+s.visits.length*(freshFaces q r A).card ∧
    (s.lost.card:ℝ) ≤ (Fintype.card (Role sw):ℝ)*((ν*N+C*s.visits.length)*D) := by
  exact ServiceTrace.global s (fun _ _=>card_image_le) hD hC

theorem ranks_on {V : Type} [DecidableEq V] {physical : Finset (Finset V)}
    {samples : Finset (Role sw × Finset V)} {draw : Prepared univ (powersetCard r) physical samples N D ν C}
    (s : PhysicalHistory draw n) (hrank : ∀ B∈physical,B.card=q) :
    (∀ f∈s.used,f.card=r) ∧ (∀ B∈s.lost,B.card=q) := by
  refine ⟨?_,?_⟩
  · intro f hf
    rcases mem_union.mp hf with inK | history
    · obtain ⟨i,_,ki⟩ := mem_biUnion.mp inK
      obtain ⟨B,state⟩ := (draw.service i (mem_univ _)).initial_state
      obtain ⟨P,_,_,act⟩ := (draw.service i (mem_univ _)).witness state
      obtain ⟨T,_,_,cover⟩ := act ∅ (empty_subset _)
      have inCover : f∈covered (powersetCard r) T := cover ▸ mem_union_left _ ki
      obtain ⟨e,_,inside⟩ := (mem_covered _).mp inCover
      exact (mem_powersetCard.mp inside).2
    · obtain ⟨u,_,fu⟩ := mem_biUnion.mp history
      obtain ⟨e,he,rfl⟩ := mem_image.mp fu
      exact (card_image_of_injective _ u.injective).trans (mem_freshFaces.mp he).1.1
  · intro B hB
    obtain ⟨_,_,inHost⟩ := mem_biUnion.mp hB
    exact hrank B (mem_sdiff.mp inHost).1

theorem ranks (s : RoleHistory p) (hrank : ∀ B∈host,B.card=q) :
    (∀ f∈s.used,f.card=r) ∧ (∀ B∈s.lost,B.card=q)  := ranks_on s hrank

end RoleHistory
end DesignThresholds.Switch
