module

public import DesignThresholds.PartiteArmTrial
public import DesignThresholds.SwitchActivation

@[expose] public section

/-! Successful partite switch visits pin every role on the persistent service
draw and record their arms in the fresh physical incidence list. -/
noncomputable section
namespace DesignThresholds.Switch.Partite
open Finset Bulk.Partite Shared
open scoped Classical
variable {q r n N : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Zero A]
variable {sw : Pattern q r A} {full Z : Finset (Finset (Vertex q n))}
variable {x : Finset (Vertex q n)→Mask.Outcome (Mask.Palette q r)}
variable {S : Finset (Role sw × Finset (Vertex q n))} {D ν C : ℝ}
variable {p : Prepared univ (powersetCard r) (Mask.Partite.host q r full Z x) S N D ν C}

/-- All requirements on the same next visit, including the saved arms and the
pinned role requests. A later cancellation may remove the visit from the
selected subfamily without rolling back these records. -/
def Served (s : PhysicalHistory p n) (g : Fin q→Fin n) (F : Finset (Finset (Vertex q n)×Finset (Vertex q n))) : Prop :=
  ∃ v : Visit q A n (Vertex q n), ∃ t : PhysicalHistory p n, v.g=order g ∧
    (∀ i,v.f i∈alphabet n i) ∧ v.faces r⊆Mask.Partite.vertices full x ∧
    (∀ a : Arm q r,(armFace v.g a,v.row sw (.inr a))∈F ∧ v.row sw (.inr a)∉Z) ∧
    t.visits=s.visits++[v] ∧ (∀i,t.current i⊆s.current i) ∧ s.used⊆t.used ∧ s.lost⊆t.lost

theorem serve_choice (s : PhysicalHistory p n) (g : Fin q→Fin n) {f : Fresh q A→Vertex q n}
    (choose : f∈Switch.available sw (order g) (Mask.Partite.available sw g full Z x) s.used
      (fun i=>Pruning.support (s.current i))) {F} (bits : armCode sw (order g) f⊆F) : Served s g F := by
  obtain ⟨pool,fresh,can⟩ := mem_filter.mp choose
  obtain ⟨base,tint⟩ := mem_filter.mp pool
  obtain ⟨raw,types⟩ := mem_filter.mp base
  obtain ⟨inj,good,allowed⟩ := (mem_uncoloured ..).mp raw
  let v : Visit q A n (Vertex q n) := ⟨order g,f,inj⟩
  have clean : Disjoint (v.faces r) s.used := by
    apply disjoint_left.mpr
    intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact fresh a ha
  obtain ⟨t,append,shrinks,grows,loss⟩ := s.install v clean can
  refine ⟨v,t,rfl,types,?_,?_,append,shrinks,grows,loss⟩
  · intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    exact mem_filter.mpr ⟨good a ha,_,tint ⟨a,ha⟩⟩
  · intro a
    have row : v.row sw (.inr a)=(sw.arm a).image (place (order g) f) := map_eq_image v.emb _
    rw [row]
    exact ⟨bits (mem_armCode sw (order g) f a),allowed _ (mem_union_right _ (sw.arm_mem a))⟩

/-- Conditional on any previously installed and cancelled visits, a physical
list trial serves this root with a uniform positive probability. -/
theorem served_trial (sw : Pattern q r A) (hr : 0<r) {α : ℝ} (ap : 0<α) :
    ∃ σ > (0:ℝ),∀ n (g : Fin q→Fin n) (full Z : Finset (Finset (Vertex q n)))
      (x : Finset (Vertex q n)→Mask.Outcome (Mask.Palette q r)) {S : Finset (Role sw × Finset (Vertex q n))}
      {N : ℕ} {D ν C : ℝ} (p : Prepared univ (powersetCard r) (Mask.Partite.host q r full Z x) S N D ν C)
      (s : PhysicalHistory p n), 2≤(n:ℝ)^(q-r) → 0<n →
      α*(n:ℝ)^Fintype.card (Fresh q A)≤(Mask.Partite.available sw g full Z x).card →
      (∀ T⊆univ.map (order g),T.card<r → (degree s.used T:ℝ)≤σ*(n:ℝ)^(r-T.card) ∧
        (degree s.lost T:ℝ)≤σ*(n:ℝ)^(q-T.card)) →
      (α/2)*Real.exp (-2*(q.choose r:ℝ))/(1+(q.choose r:ℝ)*q)^((q.choose r)*(q-r))≤
        Bernoulli.prob (listPool r g) (((n:ℝ)^(q-r))⁻¹) (Served s g) := by
  obtain ⟨σ,pos,trial⟩ := fresh_trial sw hr ap
  refine ⟨σ,pos,?_⟩
  intro n g full Z x S N D ν C p s large np supply safe
  have rank := (RoleHistory.ranks_on s (fun B hB=>(mem_partite.mp (mem_filter.mp hB).1).1)).1
  apply (trial n g full Z s.used x (fun i=>Pruning.support (s.current i)) large np supply rank safe).trans
  apply Bernoulli.prob_mono_event (by positivity) (inv_le_one_of_one_le₀ (by linarith only [large]))
  rintro F _ ⟨f,choose,bits⟩
  exact serve_choice s g choose bits

end DesignThresholds.Switch.Partite

namespace DesignThresholds.Switch.Partite
open Finset Bulk.Partite Shared RefinedAbsorption
open scoped Classical
variable {q r n N : ℕ} {A T : Type*} [Fintype A] [DecidableEq A] [Zero A] [Fintype T] [DecidableEq T]
variable {sw : Pattern q r A} {full Z : Finset (Finset (Vertex q n))}
variable {x : Finset (Vertex q n)→Mask.Outcome (Mask.Palette q r)}
variable {S : Finset (Role sw × Finset (Vertex q n))} {D ν C : ℝ}
variable {p : Prepared univ (powersetCard r) (Mask.Partite.host q r full Z x) S N D ν C}

/-- Every surviving ticket has its own distinct visit. Once the deterministic
template provides an active ticket packing for each balanced leftover, the
sampled partite visits and the shared services give its physical decomposition. -/
theorem template_absorber (s : PhysicalHistory p n) (pos : T ↪ Fin s.visits.length)
    (A₀ live layers : Finset (Finset (Vertex q n))) (apart : Disjoint A₀ live)
    (mask : ∀ v∈s.visits,v.faces r⊆Mask.Partite.vertices full x)
    (off : Disjoint (A₀∪live) (Mask.Partite.vertices full x))
    (arms : ∀i : T,∀ a : Arm q r,(s.visits.get (pos i)).row sw (.inr a)∈layers \ Z)
    (roles : ∀i,roleSample (Mask.Partite.host q r full Z x) S i⊆layers \ Z)
    (template : ∀ L⊆live,Robust.Balanced q r n (fun f=>if f∈L then 1 else 0) →
      ∃ on : Finset T, Matching (fun i=>(s.visits.get (pos i)).rootFaces r) on ∧
        covered (fun i=>(s.visits.get (pos i)).rootFaces r) on=A₀∪L) :
    let extra := (univ : Finset T).biUnion fun i=>(s.visits.get (pos i)).faces r
    let finalA := univ.biUnion p.K ∪ extra ∪ A₀
    Disjoint finalA live ∧ finalA⊆A₀∪Mask.Partite.vertices full x ∧
      ∀ L⊆live,Robust.Balanced q r n (fun f=>if f∈L then 1 else 0) →
        ∃ B⊆layers \ Z,IsDecomposition q r (finalA∪L) B := by
  intro extra finalA
  have usedMask : s.used⊆Mask.Partite.vertices full x := by
    apply RoleHistory.used_subset_on s _ _ mask
    intro b hb f hf
    obtain ⟨_,_,all,a,tint⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨all hf,_,tint ⟨f,hf⟩⟩
  have inHist (i : T) := List.get_mem s.visits (pos i)
  have extras : univ.biUnion p.K∪extra⊆Mask.Partite.vertices full x := by
    apply union_subset (subset_union_left.trans usedMask)
    exact biUnion_subset.mpr (fun i _=>mask _ (inHist i))
  refine ⟨disjoint_union_left.mpr ⟨off.symm.mono extras subset_union_right,apart⟩,
    union_subset (extras.trans subset_union_right) subset_union_left,?_⟩
  intro L sub balanced
  obtain ⟨on,packing,cov⟩ := template L sub balanced
  have sep (i j : T) (ne:i≠j) : Disjoint ((s.visits.get (pos i)).faces r) ((s.visits.get (pos j)).faces r) := by
    rcases lt_or_gt_of_ne (pos.injective.ne ne) with lt|gt
    · exact List.pairwise_iff_get.mp s.distinct _ _ lt
    · exact (List.pairwise_iff_get.mp s.distinct _ _ gt).symm
  have dis := off.mono (union_subset_union_right sub) usedMask
  obtain ⟨B,hB,h⟩ := RoleHistory.activate_on s univ on (fun i=>s.visits.get (pos i)) (subset_univ _)
    (fun i _=>inHist i) (fun i _ j _=>sep i j) _ layers Z packing cov dis (fun i _=>arms i) roles
    (fun _ hb=>(mem_partite.mp (mem_filter.mp hb).1).1)
  exact ⟨B,hB,by simpa only [finalA,extra,←union_assoc] using h⟩

end DesignThresholds.Switch.Partite
