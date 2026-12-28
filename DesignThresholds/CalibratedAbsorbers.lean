module

public import DesignThresholds.PhysicalPieces
public import DesignThresholds.StaticAbsBatch

@[expose] public section

/-! Attach a rooted absorber to each candidate piece. Its source budget counts
old faces in the whole copy pool at each size below the rank. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset PartiteLift PartiteAbsorber Replacement Choices
open scoped Classical
variable {q n h : ℕ} {T : Type} [Fintype T]
variable {rows : T→Finset (Physical q n)} {X : Finset (Physical q n)} {G : Network rows X}

private theorem degree_join (J K : Finset (Physical q n)) (C : Physical q n) :
    (degree (J∪K) C:ℝ)≤ degree J C+degree K C := by
  unfold degree
  rw [filter_union]
  exact_mod_cast card_union_le ..

def poolBudget (h : ℕ) (B : ℕ→ℝ) := (∑ j∈range (h+1),B j)+1

theorem poolBudget_pos (h : ℕ) (B : ℕ→ℝ) (pos : ∀ j,0<B j) : 0<poolBudget h B :=
  add_pos_of_nonneg_of_pos (sum_nonneg (fun j _ => (pos j).le)) zero_lt_one

theorem copy_pool_bound (z : PlacedCopies G (h+1)) (B : ℕ→ℝ) (pos : ∀ j,0<B j) (ξ : ℝ) (ep : 0≤ξ)
    (base : ∀ C : Physical q n,C.card≤h → (degree z.base C:ℝ)≤B C.card*ξ*(n:ℝ)^(h+1-C.card))
    (guests : ∀ C : Physical q n,C.card≤h → (degree X C:ℝ)≤ξ*(n:ℝ)^(h+1-C.card))
    (C : Physical q n) (small : C.card≤h) :
    (degree z.pool C:ℝ)≤poolBudget h B*ξ*(n:ℝ)^(h+1-C.card) := by
  have level : B C.card≤ ∑j∈range (h+1),B j := single_le_sum (fun j _=>(pos j).le) (mem_range.mpr (by omega))
  have cap := (degree_join z.base X C).trans (add_le_add (base C small) (guests C small))
  rw [PlacedCopies.pool,z.support]
  apply cap.trans
  rw [show B C.card*ξ*(n:ℝ)^(h+1-C.card)+ξ*(n:ℝ)^(h+1-C.card)=(B C.card+1)*ξ*(n:ℝ)^(h+1-C.card) by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add level (le_refl (1:ℝ))) ep) (by positivity)

theorem prepare_absorbers (z : PlacedCopies G (h+1))
    (blocks : ∀ t,∑ f∈rows t,Template.Copies.indicator {f}∈balancedGroup q (h+1) n)
    (d vars b : ℕ) (width : ∀ j : Piece G,(members G j).card≤d)
    (near : ∀ a : Atom G,(univ.filter (fun j => a∈members G j)).card≤120)
    (room : d*max 1 (copyWidth q (h+1))*(h+1)<n)
    (pattern : ∀ (O : Physical q n) (J : Finset (Physical q n)), O.card≤d*max 1 (copyWidth q (h+1))*(h+1) → O.card<n →
      J⊆O.powersetCard (h+1) → J⊆partite q n (h+1) → Robust.Balanced q (h+1) n (fun e => if e∈J then 1 else 0) →
      ∃ N≤vars,Nonempty (ColoredRooted O J (h+1) N b))
    {n₀ : ℕ} {D : ℕ→ℝ} {a ξ δ₀ ε₀ : ℝ}
    (cal : PlacementCalibration (h+1) (b*2^(h+1)) (d*max 1 (copyWidth q (h+1))*(h+1)+vars) b
      (120*a*b) a D δ₀ ε₀ n₀)
    (rq : h+1<q) (hn : n₀≤n) (ep : 0<ξ) (small : ξ≤ε₀) (ap : 0≤a) (scale : 1≤ξ*n)
    (pool : ∀ C : Physical q n,C.card≤h → (degree z.pool C:ℝ)≤a*ξ*(n:ℝ)^(h+1-C.card)) :
    ∃ data : Piece G→AbsData q n,(∀j,AbsValid h b (fullHost q n) z.pool (z.piece j) (data j)) ∧
      (∀i j,i≠j → Disjoint (data i).extra (data j).extra) ∧ ∀ C : Physical q n,C.card≤h →
        (degree (univ.biUnion (fun j => (data j).extra)) C:ℝ)≤D C.card*ξ*(n:ℝ)^(h+1-C.card) := by
  obtain ⟨data,valid,sep,load⟩ := static_abs_batch univ z.piece z.pool (fun j _ => z.piece_rank j)
    (fun j _ => z.piece_balanced blocks j) (fun j _ => z.piece_ground d width j) room pattern cal rq hn ep small ap scale
    (fun C hc => by have sz := (mem_partite.mp hc).1;simpa [sz] using pool C sz.le)
    (fun C sc => by
      have charge := Nat.cast_le (α:=ℝ).mpr (z.source_pieces near C)
      push_cast at charge
      have total := mul_le_mul_of_nonneg_left (pool C sc) (show (0:ℝ)≤120 by norm_num)
      exact (mul_le_mul_of_nonneg_right (charge.trans total) (Nat.cast_nonneg b)).trans_eq (by ring))
  exact ⟨data,fun j => valid j (mem_univ _),fun i j ne => sep (mem_univ i) (mem_univ j) ne,load⟩

end DesignThresholds.PartiteList
