module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic

@[expose] public section

/-! The four-to-one projection between consecutive dyadic torus levels.
The calculation applies before choosing a graph on those levels. -/
noncomputable section
namespace DesignThresholds.PartiteBox.Tower
open Finset
open scoped Classical

abbrev Torus (k : ℕ) := ZMod (2^k) × ZMod (2^k)

def reduceCoord (k : ℕ) : ZMod (2^(k+1))→+*ZMod (2^k) :=
  ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ k)) _

def lowerLevel (k : ℕ) : Torus (k+1)→+Torus k :=
  ((reduceCoord k).toAddMonoidHom.comp (AddMonoidHom.fst ..)).prod
    ((reduceCoord k).toAddMonoidHom.comp (AddMonoidHom.snd ..))

theorem lower_onto (k : ℕ) : Function.Surjective (lowerLevel k) := by
  rintro ⟨x,y⟩
  obtain ⟨u,ux⟩ := ZMod.castHom_surjective (pow_dvd_pow 2 (Nat.le_succ k)) x
  obtain ⟨v,vy⟩ := ZMod.castHom_surjective (pow_dvd_pow 2 (Nat.le_succ k)) y
  exact ⟨(u,v),Prod.ext ux vy⟩

private theorem equal_fibers {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq H] [Fintype G]
    (f : G→+H) (onto : Function.Surjective f) (x y : H) :
    (univ.filter (fun u => f u=x)).card=(univ.filter (fun u => f u=y)).card := by
  obtain ⟨d,hd⟩ := onto (y-x)
  let e := Equiv.addRight d
  have eq : (univ.filter (fun u => f u=x)).map e.toEmbedding=univ.filter (fun u => f u=y) := by
    ext u
    constructor
    · intro mem
      obtain ⟨v,hv,rfl⟩ := mem_map.mp mem
      apply mem_filter.mpr ⟨mem_univ _,?_⟩
      change f (v+d)=y
      rw [map_add,(mem_filter.mp hv).2,hd];abel
    · intro mem
      obtain hy := (mem_filter.mp mem).2
      exact mem_map.mpr ⟨u-d,mem_filter.mpr ⟨mem_univ _,by rw [map_sub,hy,hd];abel⟩,sub_add_cancel ..⟩
  rw [←eq,card_map]

theorem torus_size (k : ℕ) : Fintype.card (Torus k)=4^k := by
  rw [Fintype.card_prod,ZMod.card,←mul_pow]
  rfl

theorem four_children (k : ℕ) (v : Torus k) : (univ.filter (fun u => lowerLevel k u=v)).card=4 := by
  let f := lowerLevel k
  have fibers := sum_card_fiberwise_eq_card_filter (univ : Finset (Torus (k+1))) (univ : Finset (Torus k)) f
  have flat : ∀ u,(univ.filter (fun t => f t=u)).card=(univ.filter (fun t => f t=v)).card := fun u =>
    equal_fibers f (lower_onto k) u v
  simp only [flat,sum_const,nsmul_eq_mul,card_univ,mem_univ,filter_true,torus_size,pow_succ] at fibers
  exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0<(4:ℕ)) k) fibers

end DesignThresholds.PartiteBox.Tower
