module

public import DesignThresholds.TowerExpansion

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Uniform local degree and level sizes in the four-to-one tower. -/
noncomputable section
namespace DesignThresholds.PartiteBox.Tower
open Finset
open scoped Classical
variable {V U E F L : Type*}

def valency [Fintype E] (ends : E→V×V) (v : V) : ℕ :=
  ∑ e,((if (ends e).1=v then 1 else 0)+(if (ends e).2=v then 1 else 0))

def moveEnds (move : L→Equiv.Perm U) (e : U×L) : U×U := (e.1,move e.2 e.1)

theorem move_degree [Fintype U] [Fintype L] (move : L→Equiv.Perm U) (v : U) :
    valency (moveEnds move) v=2*Fintype.card L := by
  unfold valency
  rw [←univ_product_univ,sum_product_right]
  simp only [moveEnds,sum_add_distrib]
  have count (l : L) : (∑ u : U,if move l u=v then 1 else 0)=1 := by
    simpa only [Equiv.apply_eq_iff_eq_symm_apply] using
      (show (∑ u : U,if u=(move l).symm v then 1 else 0)=1 from by simp)
  simp [count];omega

theorem move_edges (move : L→Equiv.Perm U) (old : E→V×V) (p : U→V) [Fintype U] [Fintype E] [Fintype L]
    (v : U) : valency (attachEnds old (moveEnds move) p) (.inr v)=2*Fintype.card L+1 := by
  simp only [valency,Fintype.sum_sum_type,attachEnds,Sum.inl_ne_inr,if_false,add_zero,sum_const_zero,zero_add,
    Sum.inr.injEq,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  change valency (moveEnds move) v+_=_
  rw [move_degree]

theorem preceding_degree [Fintype U] [Fintype E] [Fintype F] (new : F→U×U) (old : E→V×V)
    (p : U→V) (v : V) :
    valency (attachEnds old new p) (.inl v)=valency old v+(univ.filter (fun u => p u=v)).card := by
  simp [valency,Fintype.sum_sum_type,attachEnds]

theorem lifted_fiber {A : Type*} [Fintype U] (top : A↪V) (p : U→A)
    (four : ∀ a,(univ.filter (fun u => p u=a)).card=4) (v : V) :
    (univ.filter (fun u => (top ∘ p) u=v)).card=(if v∈Set.range top then 4 else 0) := by
  by_cases inTop : v∈Set.range top
  · obtain ⟨a,rfl⟩ := inTop
    simp [four]
  · have no (u : U) : top (p u)≠v := fun eq => inTop ⟨_,eq⟩
    simp [no,inTop]

/-- A frame records the active horizontal level in the whole finite graph
and reserves four incident edges at each of its vertices for the next level. -/
structure Frame (U L : Type) [Fintype U] [Fintype L] (move : L→Equiv.Perm U) where
  Node : Type
  Edge : Type
  Rel : Type
  [nodeFinite : Fintype Node]
  [edgeFinite : Fintype Edge]
  [relFinite : Fintype Rel]
  ends : Edge→Node×Node
  top : U↪Node
  row : U×L↪Edge
  projects : ∀ e,ends (row e)=(top e.1,top (move e.2 e.1))
  cycles : CycleFamily ends Rel 4
  charge : Charges ends top
  room : ∀ v,valency ends v+(if v∈Set.range top then 4 else 0)≤2*Fintype.card L+5

attribute [instance] Frame.nodeFinite Frame.edgeFinite Frame.relFinite

variable {U A L : Type} [Fintype U] [Fintype A] [Fintype L]
variable {m : L→Equiv.Perm U} {m' : L→Equiv.Perm A}

def Frame.extend (g : Frame U L m) (p : A→U) (regular : ∀ u,(univ.filter (fun a => p a=u)).card=4)
    (compat : ∀ l a,p (m' l a)=m l (p a)) : Frame A L m' where
  Node := g.Node⊕A
  Edge := Edges g.Edge (A×L) A
  Rel := g.Rel⊕(A×L)
  ends := attachEnds g.ends (moveEnds m') (g.top ∘ p)
  top := Function.Embedding.inr
  row := Function.Embedding.inl.trans Function.Embedding.inr
  projects := fun _ => rfl
  cycles := attach g.ends (moveEnds m') (g.top ∘ p) (fun e => g.row (p e.1,e.2)) (fun e => by
    simp only [g.projects,moveEnds,Function.comp_apply,compat]) g.cycles
  charge := attach_charges g.ends (moveEnds m') g.top p regular g.charge
  room := by
    rintro (v|a)
    · have no : Sum.inl v∉Set.range (Function.Embedding.inr : A ↪ g.Node⊕A) := by simp
      rw [ite_eq_right no,add_zero,preceding_degree,lifted_fiber g.top p regular]
      have cost := g.room v
      by_cases hit : v∈Set.range g.top <;> simpa only [hit,if_true,if_false] using cost
    · simp [move_edges,show Sum.inr a∈Set.range (Function.Embedding.inr : A ↪ g.Node⊕A) from ⟨a,rfl⟩]

end DesignThresholds.PartiteBox.Tower
