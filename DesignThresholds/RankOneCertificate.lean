module

public import DesignThresholds.RankOneTrace

@[expose] public section

/-! The finite terminal service certificate on the actual pre-generated arm bits. -/
noncomputable section
namespace DesignThresholds.RankOne
open Finset Bulk.Partite Switch
open scoped Classical
set_option synthInstance.maxSize 512
variable {q n : ℕ} {A : Type} [Fintype A] [DecidableEq A] [Zero A]
/-- Actual terminal data before the rank-one closure and subreserve selection. -/
def Completed (e : ArmData q n A) (B M : ℕ) (X fixed : Finset (Face q n)) (χ θ : ℝ)
    (F : ArmState.Bits q n) : Prop :=
  ∃ k : ℕ,∃ (s : ArmState e B M k X fixed),
    let T := retirements q n M s.ledger.tried s.ledger.failed
    (T.card:ℝ)≤χ*n ∧ (s.ledger.snap.aux.card:ℝ)≤θ*n ∧
    (∀v∈s.history.visits,v.faces 1⊆Mask.Partite.vertices e.full e.x) ∧
    ∃ idx : ↥s.ledger.snap.blocks ↪ Fin s.history.visits.length,
      ∀i,ArmState.Saved (s.history.visits.get (idx i)) i.val F e

end DesignThresholds.RankOne
