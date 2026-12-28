module

public import DesignThresholds.PieceBalance
public import DesignThresholds.StaticBatches

@[expose] public section

/-! Physical partite faces underlying signed list atoms. Actual atoms are
in bijection with the fixed guest faces, with one potential positive copy
at each such face and none elsewhere. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset PartiteLift Template.Copies Choices
open scoped Classical
variable {q n r : ℕ} {T : Type} [Fintype T]
local notation "Face" => Physical q n

def copySource (q r : ℕ) := 1171*(2*q.choose r+1)*copyWidth q r

namespace Choices
variable {F : Type} {rows : T→Finset F} {X : Finset F} (G : Network rows X)

omit [Fintype T] in
theorem actual_exists {f : F} (hf : f∈X) : ∃ a : Atom G,a.1=f ∧ actual G a=true := by
  let i : Actual X f := ⟨0,by simp [hf]⟩
  exact ⟨⟨f,.inr (.inl (.inr i))⟩,rfl,rfl⟩

omit [Fintype T] in
theorem actual_mem (a : Atom G) (old : actual G a=true) : a.1∈X := by
  rcases a with ⟨f,(x|x)⟩
  · cases x <;> cases old
  · rcases x with (x|x)
    · rcases x with (t|i)
      · cases old
      · by_contra miss;have h := i.isLt;simp [miss] at h
    · cases old

omit [Fintype T] in
theorem actual_unique (a b : Atom G) (ha : actual G a=true) (hb : actual G b=true) (eq : a.1=b.1) : a=b := by
  have identify {f : F} (u : At G f) (on : actual G ⟨f,u⟩=true) :
      ∃ i : Actual X f,u=.inr (.inl (.inr i)) := by
    rcases u with (x|x)
    · cases x <;> cases on
    · rcases x with (x|x)
      · rcases x with (x|i)
        · cases on
        · exact ⟨i,rfl⟩
      · cases on
  rcases a with ⟨f,u⟩;rcases b with ⟨g,v⟩
  change f=g at eq;subst g
  obtain ⟨i,rfl⟩ := identify u ha;obtain ⟨j,rfl⟩ := identify v hb
  have old : f∈X := actual_mem G _ ha
  have one (t : Actual X f) : t.val=0 := by have h := t.isLt;simp [old] at h;omega
  rw [show i=j from Fin.ext ((one i).trans (one j).symm)]

end Choices

def listRows [NeZero n] (L : (Fin q→Fin n)→ℕ) (r : ℕ) (t : UnitIndex L) :=
  (listBlock t).powersetCard r

theorem listRows_rank [NeZero n] (L : (Fin q→Fin n)→ℕ) (t : UnitIndex L) :
    listRows L r t⊆partite q n r := by
  intro f hf
  have host := Bulk.Partite.graph_legal univ t.1
  have legal := Bulk.Partite.downward host (mem_powersetCard.mp hf).1
  rwa [(mem_powersetCard.mp hf).2] at legal

theorem listRows_size [NeZero n] (L : (Fin q→Fin n)→ℕ) (t : UnitIndex L) :
    (listRows L r t).card=q.choose r := by simp [listRows,listBlock]

theorem listRows_balanced [NeZero n] (L : (Fin q→Fin n)→ℕ) (t : UnitIndex L) :
    ∑ f∈listRows L r t,indicator {f}∈balancedGroup q r n := by
  have eq : (∑ f∈listRows L r t,indicator {f})=indicator (listRows L r t) := by
    funext e;simp [indicator,Finset.sum_apply]
  rw [eq]
  exact boundary_balanced (by simp [listBlock,mem_partite])

theorem choice_counts [NeZero n] (X : Finset Face) (xr : X⊆partite q n r) (L : (Fin q→Fin n)→ℕ)
    (fills : Fills r (faceCapacity X) L) (Y : Finset Face) (sub : Y⊆X) (bal : Robust.Balanced q r n (fun e => if e∈Y then 1 else 0)) :
    ∃ P M : Finset (UnitIndex L),∀ f : Face,
      (P.filter (fun t => f∈listRows L r t)).card=(M.filter (fun t => f∈listRows L r t)).card+if f∈Y then 1 else 0 := by
  obtain ⟨P,M,_,eq⟩ := choices_at_faces X L fills Y sub bal
  refine ⟨P,M,?_⟩;intro f
  by_cases valid : f∈partite q n r
  · simpa only [listRows,mem_powersetCard,(mem_partite.mp valid).1,and_true] using eq f valid
  · have miss (t : UnitIndex L) : f∉listRows L r t := fun h => valid (listRows_rank L t h)
    simp [miss,show f∉Y from fun h => valid (xr (sub h))]

end DesignThresholds.PartiteList
