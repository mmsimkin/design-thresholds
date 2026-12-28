module

public import DesignThresholds.TensorBox
public import DesignThresholds.GabberTower

@[expose] public section

/-! Integer path chains on a connected graph and a one-coordinate section
of the augmented incidence matrix. A vertex is represented by a fixed base
vertex together with the edges of a path from the base. -/
noncomputable section
namespace DesignThresholds.PartiteBox.Tensor
open Finset
open scoped Classical
variable {V E : Type*} [Fintype E]

structure Paths (ends : E→V×V) (base : V) where
  flow : V→E→ℤ
  boundary : ∀ u v,∑ e,entry ends v (.inl e)*flow u e=
    (if u=v then 1 else 0)-(if base=v then 1 else 0)

theorem path_flow (ends : E→V×V) {u w : V} (h : Tower.Path ends u w) :
    ∃ z : E→ℤ,∀ v,∑ e,entry ends v (.inl e)*z e=(if w=v then 1 else 0)-(if u=v then 1 else 0) := by
  induction h with
  | rel a b h =>
    obtain ⟨t,ht⟩ := h
    exact ⟨fun e => if t=e then 1 else 0, fun v => by simp [mul_ite,entry,ht]⟩
  | refl a => exact ⟨0,by simp⟩
  | symm a b _ ih =>
    obtain ⟨z,hz⟩ := ih
    exact ⟨-z,fun v => by simp [hz]⟩
  | trans a b c _ _ ih ij =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨y,hy⟩ := ij
    exact ⟨z+y,fun v => by simp [mul_add,sum_add_distrib,hz,hy]⟩

def connected_paths (ends : E→V×V) (base : V) (conn : ∀ u,Tower.Path ends base u) : Paths ends base where
  flow := fun u => Classical.choose (path_flow ends (conn u))
  boundary := fun u => Classical.choose_spec (path_flow ends (conn u))

def Paths.coeff {ends : E→V×V} {base : V} (p : Paths ends base) (u : V) : E⊕V→ℤ
  | .inl e => p.flow u e
  | .inr w => if w=base then 1 else 0

theorem Paths.resolve [Fintype V] {ends : E→V×V} {base : V} (p : Paths ends base) (u v : V) :
    ∑ c,entry ends v c*p.coeff u c=if u=v then 1 else 0 := by
  rw [Fintype.sum_sum_type]
  change (∑ e,entry ends v (.inl e)*p.flow u e)+(∑ w,entry ends v (.inr w)*(if w=base then 1 else 0))=_
  rw [p.boundary]
  simp [mul_ite,entry]

end DesignThresholds.PartiteBox.Tensor
