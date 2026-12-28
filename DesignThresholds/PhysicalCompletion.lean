module

public import DesignThresholds.PostPrecover
public import DesignThresholds.FreshBulk
public import RefinedAbsorption.Basic

@[expose] public section

/-! Deterministic activation and physical disjointness at the end of §8. -/
noncomputable section
open scoped Classical
namespace DesignThresholds.Precover
open Finset
variable {n q r lam : ℕ} {γ : ℝ}

/-- Physical preparation for the final independent main and auxiliary draws.
It describes the already sampled absorber, its actual response for every
admissible subset of the reserve, and the pre-sampling reserve supply. -/
structure Preparation (D : OrdinaryData q r lam n γ) (m : Finset (Fin n)→ℕ)
    (originalZ installed : Finset (Finset (Fin n))) (β : ℝ) where
  A : Finset (Finset (Fin n))
  apart : Disjoint A D.special
  initial : ∀ e∈ordinary n r, m e=D.initial e + if e∈A then 1 else 0
  original : originalZ⊆D.forbidden
  reserved : installed⊆D.forbidden
  available : ∀ e∈D.protectedFaces,0<D.initial e
  supply : ∀ e∈ordinary n r,Robust.GoodFace D.D e → e∉D.damaged →
    β*(n:ℝ)^(q-r) ≤ (ReserveThinning.central (Bulk.Ordinary.host q D.forbidden) D.special r e).card
  activate : ∀ L⊆D.special, RefinedAbsorption.IsDivisible q r L →
    ∃ W⊆installed \ originalZ,RefinedAbsorption.IsDecomposition q r (A∪L) W

private theorem divisible_of_bits {v : Finset (Fin n)→ℕ} (div : Robust.OrdinaryDivisible q r n v)
    {L : Finset (Finset (Fin n))} (rank : L⊆ordinary n r)
    (bits : ∀ e∈ordinary n r,v e=if e∈L then 1 else 0) : RefinedAbsorption.IsDivisible q r L := by
  intro T small
  have test := div T.card small T (mem_ordinary.mpr rfl)
  have counts : (∑ e∈star (ordinary n r) T,v e)=degree L T := by
    rw [sum_congr (s₁:=star (ordinary n r) T) rfl (fun e he => bits e (mem_filter.mp he).1),sum_boole]
    apply congrArg card
    ext e
    simp only [star,mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨rank h.1,h.2⟩,h.1⟩⟩
  rwa [counts] at test

private theorem add_degrees {V : Type*} [DecidableEq V] {X Y : Finset (Finset V)}
    (dis : Disjoint X Y) (e : Finset V) : degree (X∪Y) e=degree X e+degree Y e := by
  simp only [degree,filter_union]
  exact card_union_of_disjoint (dis.mono (filter_subset ..) (filter_subset ..))

namespace Preparation
variable {D : OrdinaryData q r lam n γ} {m : Finset (Fin n)→ℕ}
    {originalZ installed : Finset (Finset (Fin n))} {β : ℝ} (P : Preparation D m originalZ installed β)
include P

/-- A successful precover and a bulk that leaves exactly an unspecified
subset of Y yield a physical decomposition of the original multiple demand. -/
theorem finish {early main aux Y : Finset (Finset (Fin n))} (sampled : Y⊆early) (pack : D.Packing Y)
    (bulk : Bulk.Ordinary.Leaves r (D.remainder Y) D.special
      ((main∪aux)∩Bulk.Ordinary.host q (D.forbidden∪Y))) :
    Robust.Decomposes (ordinary n r) originalZ m (early∪main∪aux∪installed) := by
  obtain ⟨B,blocks,L,remaining,counts⟩ := bulk
  have allowed := blocks.trans inter_subset_right
  have bFit (e) (face : e∈ordinary n r) : degree B e≤D.remainder Y e := by rw [counts e face];exact Nat.sub_le ..
  have rDiv := Robust.ordinaryDivisible_sub_degree (D.post_divisible pack) (allowed.trans sdiff_subset) bFit
  have bits (e) (face : e∈ordinary n r) :
      D.remainder Y e-degree B e=if e∈L then 1 else 0 := by
    rw [counts e face]
    by_cases h : e∈L
    · have pos := D.reserve_positive pack P.available (remaining h)
      rw [ite_eq_left h];omega
    · simp [h]
  have admissible := divisible_of_bits rDiv (remaining.trans D.special_rank) bits
  obtain ⟨A,installedA,repair⟩ := P.activate L remaining admissible
  have byDis : Disjoint Y B := disjoint_left.mpr fun t inY inB =>
    (mem_sdiff.mp (allowed inB)).2 (mem_union_right _ inY)
  have absDis : Disjoint (Y∪B) A := by
    apply disjoint_left.mpr
    intro t main used
    have inZ := P.reserved (mem_sdiff.mp (installedA used)).1
    rcases mem_union.mp main with h|h
    · exact (mem_sdiff.mp (pack.legal h)).2 inZ
    · exact (mem_sdiff.mp (allowed h)).2 (mem_union_left _ inZ)
  refine ⟨Y∪B∪A,?_,?_⟩
  · intro t used
    rcases mem_union.mp used with packed|arm
    · rcases mem_union.mp packed with earlyChoice|bulkChoice
      · exact mem_sdiff.mpr ⟨mem_union_left _ (mem_union_left _ (mem_union_left _ (sampled earlyChoice))),
          fun h => (mem_sdiff.mp (pack.legal earlyChoice)).2 (P.original h)⟩
      · have inSamples := (mem_inter.mp (blocks bulkChoice)).1
        have sample : t∈early∪main∪aux := by
          rcases mem_union.mp inSamples with h|h
          · exact mem_union_left _ (mem_union_right _ h)
          · exact mem_union_right _ h
        exact mem_sdiff.mpr ⟨mem_union_left _ sample,fun h => (mem_sdiff.mp (allowed bulkChoice)).2
          (mem_union_left _ (P.original h))⟩
    · exact mem_sdiff.mpr ⟨mem_union_right _ (mem_sdiff.mp (installedA arm)).1,(mem_sdiff.mp (installedA arm)).2⟩
  · intro e face
    have right := P.initial e face
    have orig := pack.fit e face
    have positive (h : e∈L) : 0<D.remainder Y e := D.reserve_positive pack P.available (remaining h)
    have deg : degree A e=if e∈P.A∪L then 1 else 0 := repair.mult_eq e (mem_ordinary.mp face)
    rw [add_degrees absDis,add_degrees byDis,deg,counts e face,right]
    unfold OrdinaryData.remainder at *
    by_cases absorb : e∈P.A <;> by_cases left : e∈L
    · exact (disjoint_left.mp P.apart absorb (remaining left)).elim
    · simp [absorb,left]
      omega
    · have pos := positive left
      simp [absorb,left]
      omega
    · simp [absorb,left]
      omega

end Preparation
end DesignThresholds.Precover
