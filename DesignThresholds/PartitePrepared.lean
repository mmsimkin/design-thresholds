module

public import DesignThresholds.PartitePostPrecover
public import DesignThresholds.PartiteCompletion

@[expose] public section

/-! The interface between the completed pivot history and the sampled
absorber. The reserve and the subtracted demand are the same in both phases. -/
noncomputable section
open scoped Classical
namespace DesignThresholds.Precover.Partite
open Finset
variable {q r n lam : ℕ} {γ β : ℝ}

structure Preparation (D : Data q r lam n γ) (m : Row q n→ℕ) (Z installed : Finset (Row q n)) (β : ℝ) where
  A : Finset (Row q n)
  apart : Disjoint A D.special
  balanced : Robust.Balanced q r n m
  affordable : ∀ e∈A,0 < m e
  initial : D.initial=subtractFaces m A
  forbidden : D.forbidden=Z∪installed
  rank : installed⊆partite q n q
  available : ∀ e∈D.protectedFaces,0<D.initial e
  supply : ∀ e∈partite q n r,Robust.GoodFace D.D e → e∉D.damaged →
    β*(n:ℝ)^(q-r) ≤ (ReserveThinning.central (Bulk.Partite.host q D.forbidden) D.special r e).card
  activate : ∀ L⊆D.special,Robust.Balanced q r n (fun e=>if e∈L then 1 else 0) →
    ∃W⊆installed \ Z,RefinedAbsorption.IsDecomposition q r (A∪L) W

theorem Preparation.finish {D : Data q r lam n γ} {m : Row q n→ℕ} {Z installed : Finset (Row q n)}
    (P : Preparation D m Z installed β) {early main aux pre : Finset (Row q n)}
    (sampled : pre⊆early) (pack : D.Packing pre)
    (bulk : Bulk.Partite.Leaves r (D.remainder pre) D.special ((main∪aux)∩Bulk.Partite.host q (D.forbidden∪pre))) :
    Robust.Decomposes (partite q n r) Z m (early∪main∪aux∪installed) := by
  apply complete m P.A D.special installed Z early main aux pre P.balanced P.affordable P.apart P.rank P.activate sampled
  · rw [←P.forbidden]
    exact pack.legal
  · rw [←P.initial];exact pack.fit
  · rw [←P.initial]
    intro e he
    exact Nat.sub_pos_iff_lt.mp (D.reserve_positive pack P.available he)
  · rw [←P.initial,←P.forbidden];exact bulk
end DesignThresholds.Precover.Partite
