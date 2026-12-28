module

public import DesignThresholds.TowerDegrees
public import DesignThresholds.TorusLevels

@[expose] public section

/-! Finite towers of compatible permutations on the dyadic tori.
The last level embeds into the graph and its size controls the gaps
between consecutive graph orders. -/
noncomputable section
namespace DesignThresholds.PartiteBox.Tower
open Finset
open scoped Classical

variable {U L : Type} [Fintype U] [Fintype L]

def Frame.initial [Subsingleton U] (m : L→Equiv.Perm U) : Frame U L m where
  Node := U
  Edge := U×L
  Rel := U×L
  ends := moveEnds m
  top := Function.Embedding.refl _
  row := Function.Embedding.refl _
  projects := fun _ => rfl
  cycles := base _ (fun _ => Subsingleton.elim ..)
  charge := base_charge _
  room := by intro v;rw [move_degree];split <;> omega

variable (moves : (k : ℕ)→L→Equiv.Perm (Torus k))
variable (compat : ∀ k l u,lowerLevel k (moves (k+1) l u)=moves k l (lowerLevel k u))

def dyadic : (k : ℕ) → Frame (Torus k) L (moves k)
  | 0 => by
    letI : Subsingleton (Torus 0) := Fintype.card_le_one_iff_subsingleton.mp (by rw [torus_size];decide)
    exact Frame.initial (moves 0)
  | k+1 => (dyadic k).extend (lowerLevel k) (fun u => by
    convert four_children k u using 2; ext; simp) (compat k)

def order (k : ℕ) := Fintype.card (dyadic moves compat k).Node

theorem order_zero : order moves compat 0=1 := by
  change Fintype.card (Torus 0)=1
  rw [torus_size,pow_zero]

theorem order_step (k : ℕ) : order moves compat (k+1)=order moves compat k+4^(k+1) := by
  change Fintype.card ((dyadic moves compat k).Node⊕Torus (k+1))=_
  rw [Fintype.card_sum,torus_size];rfl

theorem top_le_order (k : ℕ) : 4^k≤order moves compat k := by
  rw [←torus_size]
  exact Fintype.card_le_of_embedding (dyadic moves compat k).top

theorem order_ratio (k : ℕ) : order moves compat (k+1)≤5*order moves compat k := by
  rw [order_step,pow_succ]
  have h := top_le_order moves compat k
  omega

theorem order_interval (m : ℕ) (hm : 0 < m) : ∃ k,m≤order moves compat k ∧ order moves compat k≤5*m := by
  let N := order moves compat
  have grow (k : ℕ) : k≤4^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ];have h := pow_pos (by decide : 0 < (4:ℕ)) k;omega
  have exist : ∃ k,m≤N k := ⟨m,(grow m).trans (top_le_order moves compat m)⟩
  refine ⟨Nat.find exist,Nat.find_spec exist,?_⟩
  cases eq : Nat.find exist with
  | zero => rw [order_zero];omega
  | succ k =>
    have less : k<Nat.find exist := by omega
    have small := Nat.find_min exist less
    exact (order_ratio moves compat k).trans (Nat.mul_le_mul_left _ (by dsimp [N] at small; omega))

/-- Every dyadic frame inherits a uniform expansion bound from its last
horizontal level. Parallel labelled rows are counted separately. -/
theorem dyadic_expansion (k : ℕ) {a : ℝ} (ap : 0<a)
    (horiz : ∀ S : Finset (Torus k),2*S.card≤Fintype.card (Torus k) →
      a*S.card≤((cut (moveEnds (moves k)) S).card:ℝ))
    (W : Finset (dyadic moves compat k).Node) (small : 2*W.card≤order moves compat k) :
    (3*a/(4+a))*W.card≤((cut (dyadic moves compat k).ends W).card:ℝ) := by
  let g := dyadic moves compat k
  exact expansion g.ends g.top g.row g.row.injective (moveEnds (moves k)) g.projects g.charge ap horiz W small

end DesignThresholds.PartiteBox.Tower
