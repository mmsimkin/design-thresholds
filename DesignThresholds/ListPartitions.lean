module

public import DesignThresholds.ActiveCopies
public import DesignThresholds.PartnerLoads
public import DesignThresholds.FillingChoices

@[expose] public section

/-! All choices of leftovers use the same linear-cost set of copied
atoms and the same bounded list of possible pieces. -/
noncomputable section
namespace DesignThresholds.PartiteList.Choices
open Finset PartiteBox
open scoped Classical
variable {F T : Type} [Fintype F] [Fintype T] {rows : T→Finset F} {X : Finset F} (G : Network rows X)

theorem select_pieces (P M : Finset T) (Y : Finset F) (inside : Y⊆X)
    (counts : ∀ f,(P.filter (fun t => f∈rows t)).card=(M.filter (fun t => f∈rows t)).card+if f∈Y then 1 else 0) :
    ∃ U : Finset (Piece G),∀ a : Atom G,(U.filter (fun j => a∈members G j)).card=
      if actual G a=true ∧ a.1∉Y then 0 else 1 := by
  have eq (f : F) : (leftSet rows P f).card=(rightSet rows X M Y f).card := by
    rw [left_size,right_size rows X M Y inside,counts f]
  choose active left right using fun f => (G f).partition _ _ (eq f)
  refine ⟨_,activate_at G P M Y active ?_ ?_⟩
  · intro f a;convert left f a using 1;congr 1;ext e;simp
  · intro f b;convert right f b using 1;congr 1;ext e;simp

theorem piece_system (rows : T→Finset F) (X : Finset F) (d : ℕ) (size : ∀ t,(rows t).card≤d) :
    ∃ G : Network rows X,
      (∀ f,Fintype.card (At G f)≤1171*(2*(univ.filter (fun t => f∈rows t)).card+(if f∈X then 1 else 0))) ∧
      (∀ j : Piece G,(members G j).card≤ max d 2) ∧
      (∀ a : Atom G,(univ.filter (fun j => a∈members G j)).card≤120) ∧
      ∀ (P M : Finset T) (Y : Finset F),Y⊆X →
        (∀ f,(P.filter (fun t => f∈rows t)).card=(M.filter (fun t => f∈rows t)).card+if f∈Y then 1 else 0) →
        ∃ U : Finset (Piece G),∀ a : Atom G,(U.filter (fun j => a∈members G j)).card=
          if actual G a=true ∧ a.1∉Y then 0 else 1 := by
  obtain ⟨G,cap,near,near'⟩ := network rows X
  exact ⟨G,fun f => local_cost G f (cap f),member_size G d size,fun a => member_load G a near near',select_pieces G⟩

end DesignThresholds.PartiteList.Choices
