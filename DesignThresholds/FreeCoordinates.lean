module

public import DesignThresholds.CoreExposure
public import DesignThresholds.ArrivalGeometry
public import DesignThresholds.FreeStarLaw
public import DesignThresholds.DependentStars

@[expose] public section

/-! Remove the stars of the low faces and a further admissible revelation.
Count the free coordinates separately for each nonlow face. -/
noncomputable section
namespace DesignThresholds.Process.Arrival
open Finset Bernoulli
open scoped Classical
variable {E I : Type} [DecidableEq E] [DecidableEq I]

omit [DecidableEq I] in
theorem old_overlap (L : Finset I) (S : I→Finset E) (f : I) (C : ℕ)
    (pair : ∀g∈L,(S f∩S g).card≤C) :
    (S f∩L.biUnion S).card≤L.card*C := by
  have sub : S f∩L.biUnion S⊆L.biUnion (fun g=>S f∩S g) := by
    intro x h;obtain ⟨sf,hl⟩ := mem_inter.mp h;obtain ⟨g,hg,hx⟩ := mem_biUnion.mp hl
    exact mem_biUnion.mpr ⟨g,hg,mem_inter.mpr ⟨sf,hx⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le_card_mul _ _ C pair)

theorem free_count (Q S old R : Finset E) (sub : S⊆Q) :
    S.card≤(S∩((Q\old)\R)).card+(S∩old).card+(S∩R).card := by
  have inc : S⊆(S∩((Q\old)\R))∪(S∩old)∪(S∩R) := by
    intro x hx
    by_cases observed : x∈R
    · exact mem_union_right _ (mem_inter.mpr ⟨hx,observed⟩)
    by_cases inOld : x∈old
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hx,inOld⟩))
    exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hx,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨sub hx,inOld⟩,observed⟩⟩))
  exact (card_le_card inc).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))

variable {V : Type} [DecidableEq V] [Fintype V]
theorem physical_core_exposure {Q F : Finset (Finset V)} {r d D C : ℕ}
    (host : StarHost Q F r d D C) (rank : ∀f∈F,f.card=r) {L : Finset (Finset V)} (lf : L⊆F)
    (k : Finset V→ℕ) (t : ℕ) (cap : ∀f∈F\L,k f≤t) {p τ : ℝ} (hp : 0≤p) (pu : p≤1)
    (m : ℝ) (room : m+L.card*C+τ≤D) (large : 32≤p*m) (small : (t:ℝ)≤3*(p*m)/4) :
    let A := Q\L.biUnion (star Q)
    Dependent.Exposure (fun H=>weight A H p) (configs A (F\L) (star Q) k) id Q (Dependent.starFamily Q F) τ ((2:ℝ)^d*p) := by
  intro A
  apply core_exposure A Q (F\L) (star Q) k _ τ hp pu
  · intro x hx
    let i : Q := ⟨x,(mem_sdiff.mp hx).1⟩
    have sub : (F\L).filter (fun f=>x∈star Q f)⊆blockFaces Q r i := by
      intro f hf
      exact mem_powersetCard.mpr ⟨(mem_filter.mp (mem_filter.mp hf).2).2,rank f (mem_sdiff.mp (mem_filter.mp hf).1).1⟩
    exact (card_le_card sub).trans (host.width i)
  · intro R _ admissible f hf notFull
    have face := (mem_sdiff.mp hf).1
    have obs := (admissible (star Q f) (mem_image.mpr ⟨f,face,rfl⟩)).resolve_left notFull
    have pair (g) (hg : g∈L) : (star Q f∩star Q g).card≤C := by
      rw [←block_pair_card Q f g (rank f face) (rank g (lf hg))]
      exact host.codegree f face g (lf hg) (fun eq=>(mem_sdiff.mp hf).2 (eq ▸ hg))
    have ol := Nat.cast_le (α:=ℝ).mpr (old_overlap L (star Q) f C pair)
    have full := Nat.cast_le (α:=ℝ).mpr (free_count Q (star Q f) (L.biUnion (star Q)) R (filter_subset ..))
    have deg := (block_star_card Q f (rank f face)).symm.trans (host.degree f face)
    rw [deg] at full
    push_cast at ol full
    have floor : m≤((star Q f∩(A\R)).card:ℝ) := by
      dsimp only [A];linarith only [room,ol,full,obs]
    have mean := mul_le_mul_of_nonneg_left floor hp
    apply free_star_half (A\R) (star Q f) hp pu (k f) (large.trans mean)
    exact (Nat.cast_le.mpr (cap f hf)).trans (small.trans (by linarith only [mean]))

end DesignThresholds.Process.Arrival
