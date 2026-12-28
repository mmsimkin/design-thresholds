module

public import DesignThresholds.TemplateTransport
public import DesignThresholds.TemplateUpdates

@[expose] public section

/-! Physical incidence counts in the two fixed states of each current absorber. -/
namespace DesignThresholds.Template.PieceStates
open Shared
variable {I E F V : Type*} [DecidableEq I] [DecidableEq E] [DecidableEq F] [DecidableEq V]
variable {live : Finset I} {abstract : I → Finset F} {bd : E → Finset V} (z : PieceStates live abstract bd)

def state (i : I) (b : Bool) := if b then z.active i else z.inactive i

/-- Equal blocks in different states or absorber records count as distinct occurrences. -/
def occurrences : Finset (I × Bool × E) :=
  live.biUnion fun i => Finset.univ.biUnion fun b => (z.state i b).image (fun e => (i,b,e))

omit [DecidableEq F] in
@[simp] theorem mem_occurrences (i : I) (b : Bool) (e : E) :
    (i,b,e) ∈ z.occurrences ↔ i ∈ live ∧ e ∈ z.state i b := by
  cases b <;> simp [occurrences,and_comm,and_left_comm]

omit [DecidableEq I] [DecidableEq E] in
private theorem owners (v : V) {B : ℕ} (abstractLoad : ∀ f, (live.filter (f ∈ abstract ·)).card ≤ B) :
    (live.filter (fun i => v ∈ z.additional i ∨ ∃ f ∈ abstract i, v ∈ z.copy f)).card ≤ max 1 B := by
  classical
  let owners := live.filter (fun i => v ∈ z.additional i ∨ ∃ f ∈ abstract i, v ∈ z.copy f)
  change owners.card ≤ _
  by_cases h : ∃ f, v ∈ z.copy f
  · obtain ⟨f,hf⟩ := h
    refine (Finset.card_le_card (t := live.filter (f ∈ abstract ·)) ?_).trans ((abstractLoad f).trans (le_max_right ..))
    intro i hi
    obtain ⟨liveI,hv⟩ := Finset.mem_filter.mp hi
    rcases hv with ha | ⟨g,hg,vg⟩
    · exact False.elim (Finset.disjoint_left.mp (z.extra_copy i liveI f) ha hf)
    · have eq : g = f := Classical.byContradiction (fun ne => Finset.disjoint_left.mp (z.copy_disjoint g f ne) vg hf)
      exact Finset.mem_filter.mpr ⟨liveI,eq ▸ hg⟩
  · refine le_trans (Finset.card_le_one.mpr (fun i hi j hj => ?_)) (le_max_left ..)
    obtain ⟨li,vi⟩ := Finset.mem_filter.mp hi
    obtain ⟨lj,vj⟩ := Finset.mem_filter.mp hj
    have extra (i : I) (hv : v ∈ z.additional i ∨ ∃ f ∈ abstract i, v ∈ z.copy f) : v ∈ z.additional i :=
      hv.resolve_right (fun ⟨f,_,hf⟩ => h ⟨f,hf⟩)
    exact Classical.byContradiction (fun ne => Finset.disjoint_left.mp (z.extra_disjoint i li j lj ne) (extra i vi) (extra j vj))

/-- Every physical face belongs to at most twice the larger of one and the abstract face load. -/
theorem occurrence_load (v : V) {B : ℕ} (abstractLoad : ∀ f, (live.filter (f ∈ abstract ·)).card ≤ B) :
    (z.occurrences.filter (fun t => v ∈ bd t.2.2)).card ≤ 2*max 1 B := by
  classical
  let owners := live.filter (fun i => v ∈ z.additional i ∨ ∃ f ∈ abstract i, v ∈ z.copy f)
  have bound := Finset.card_le_card_of_injOn (s := z.occurrences.filter (fun t => v ∈ bd t.2.2))
    (t := owners ×ˢ (Finset.univ : Finset Bool)) (fun t => (t.1,t.2.1)) (by
      rintro ⟨i,b,e⟩ h
      obtain ⟨hm,hv⟩ := Finset.mem_filter.mp h
      obtain ⟨hi,he⟩ := (z.mem_occurrences i b e).mp hm
      apply Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hi,?_⟩,Finset.mem_univ _⟩
      have cov := (mem_covered bd).mpr ⟨e,he,hv⟩
      cases b with
      | false => exact Or.inl (by simpa [state,z.inactive_cover i hi] using cov)
      | true => simpa [state,z.active_cover i hi] using cov) (by
      rintro ⟨i,b,e⟩ h ⟨j,d,g⟩ h' eq
      change (i,b) = (j,d) at eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      obtain ⟨hm,ve⟩ := Finset.mem_filter.mp h
      obtain ⟨hm',vg⟩ := Finset.mem_filter.mp h'
      obtain ⟨hi,he⟩ := (z.mem_occurrences i b e).mp hm
      obtain ⟨_,hg⟩ := (z.mem_occurrences i b g).mp hm'
      have pack : Matching bd (z.state i b) := by cases b <;> simp [state,z.active_match i hi,z.inactive_match i hi]
      rw [pack he hg ve vg])
  rw [Finset.card_product,Finset.card_univ,Fintype.card_bool,mul_comm] at bound
  exact bound.trans (Nat.mul_le_mul_left 2 (z.owners v abstractLoad))

end DesignThresholds.Template.PieceStates

namespace DesignThresholds.Template
variable {T V : Type*} [DecidableEq T] [DecidableEq V]

/-- Charge a candidate occurrence through a lower set to an actual support face
through the same set. This retains the small physical ridge degree of the support. -/
theorem lower_from_face_support (issued : Finset T) (block : T → Finset V)
    (support : Finset (Finset V)) (S : Finset V) {r B : ℕ}
    (rank : S.card ≤ r) (size : ∀ t ∈ issued, r ≤ (block t).card)
    (allowed : ∀ t ∈ issued, (block t).powersetCard r ⊆ support)
    (faceLoad : ∀ f ∈ support, (issued.filter (f ⊆ block ·)).card ≤ B) :
    (issued.filter (S ⊆ block ·)).card ≤ (support.filter (S ⊆ ·)).card * B := by
  classical
  let through := support.filter (S ⊆ ·)
  have charge : issued.filter (S ⊆ block ·) ⊆ through.biUnion (fun f => issued.filter (f ⊆ block ·)) := by
    intro t ht
    obtain ⟨ht,st⟩ := Finset.mem_filter.mp ht
    obtain ⟨f,sf,ft,fr⟩ := Finset.exists_subsuperset_card_eq st rank (size t ht)
    exact Finset.mem_biUnion.mpr ⟨f,Finset.mem_filter.mpr ⟨allowed t ht (Finset.mem_powersetCard.mpr ⟨ft,fr⟩),sf⟩,
      Finset.mem_filter.mpr ⟨ht,ft⟩⟩
  exact (Finset.card_le_card charge).trans (Finset.card_biUnion_le_card_mul _ _ _ (fun f hf =>
    faceLoad f (Finset.mem_filter.mp hf).1))

end DesignThresholds.Template
