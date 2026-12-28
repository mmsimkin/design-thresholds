module

public import DesignThresholds.LowSeparation
public import Mathlib.Algebra.Order.Ring.Abs

@[expose] public section

/-! Physical arrival coordinates and the accuracy of their star sizes,
including the first-order error needed in the critical window. -/
noncomputable section
namespace DesignThresholds.Process
open Finset Bulk.Product
open scoped Classical
variable {V : Type} [DecidableEq V]

def blockFaces (Q : Finset (Finset V)) (r : ℕ) (i : Q) := i.val.powersetCard r

/-- The parameters are all in physical blocks and faces. -/
structure StarHost (Q F : Finset (Finset V)) (r d D C : ℕ) : Prop where
  width : ∀i,(blockFaces Q r i).card≤d
  support : ∀i,blockFaces Q r i⊆F
  degree : ∀e∈F,(Bulk.Product.star (blockFaces Q r) e).card=D
  codegree : ∀e∈F,∀f∈F,e≠f →
    (Bulk.Product.star (blockFaces Q r) e ∩ Bulk.Product.star (blockFaces Q r) f).card≤C

theorem map_block_star (Q : Finset (Finset V)) {r : ℕ} (e : Finset V) (shape : e.card=r) :
    (Bulk.Product.star (blockFaces Q r) e).map (Function.Embedding.subtype _) = star Q e := by
  ext a
  simp [Bulk.Product.star,blockFaces,mem_powersetCard,shape,star,and_comm]

theorem block_star_card (Q : Finset (Finset V)) {r : ℕ} (e : Finset V) (shape : e.card=r) :
    (Bulk.Product.star (blockFaces Q r) e).card = (star Q e).card := by
  rw [←map_block_star Q e shape,card_map]

theorem block_pair_card (Q : Finset (Finset V)) {r : ℕ} (e f : Finset V) (he : e.card=r) (hf : f.card=r) :
    (Bulk.Product.star (blockFaces Q r) e ∩ Bulk.Product.star (blockFaces Q r) f).card =
      (star Q e∩star Q f).card := by
  rw [←map_block_star Q e he,←map_block_star Q f hf,←map_inter,card_map]

theorem ordinary_star_host {q r : ℕ} (rq : r<q) (n : ℕ) : StarHost (ordinary n q) (ordinary n r)
    r (q.choose r) ((n-r).choose (q-r)) (n^(q-r-1)) where
  width i := by simp [blockFaces,mem_ordinary.mp i.property]
  support _ _ inside := mem_ordinary.mpr (mem_powersetCard.mp inside).2
  degree e he := by rw [block_star_card _ _ (mem_ordinary.mp he),card_ordinary_star _ (by rw [mem_ordinary.mp he];omega),mem_ordinary.mp he]
  codegree e he f hf ne := by
    rw [block_pair_card _ _ _ (mem_ordinary.mp he) (mem_ordinary.mp hf),star_inter]
    exact ordinary_codegree_le he hf ne rq

theorem partite_star_host {q r : ℕ} (n : ℕ) : StarHost (partite q n q) (partite q n r)
    r (q.choose r) (n^(q-r)) (n^(q-r-1)) where
  width i := by simp [blockFaces,(mem_partite.mp i.property).1]
  support i e hit := by
    obtain ⟨sub,rank⟩ := mem_powersetCard.mp hit
    exact mem_partite.mpr ⟨rank,(card_image_of_injOn ((injOn_of_card_image_eq ((mem_partite.mp i.property).2.trans (mem_partite.mp i.property).1.symm)).mono sub)).trans rank⟩
  degree e he := (block_star_card _ _ (mem_partite.mp he).1).trans (card_partite_face_star he)
  codegree e he f hf ne := by
    rw [block_pair_card _ _ _ (mem_partite.mp he).1 (mem_partite.mp hf).1]
    exact card_partite_codegree_le he hf ne

/-- Versions valid uniformly after deleting O(n^(s-1)) shared outcomes
follow by subtracting their number. Here the untrimmed leading term and
its one-order-smaller error are both explicit. -/
theorem binomial_star_accuracy {n r s : ℕ} (enough : r+s≤n) :
    (n:ℝ)^s-((r+s:ℕ):ℝ)*s*(n:ℝ)^(s-1) ≤ s.factorial*((n-r).choose s:ℝ) ∧
    s.factorial*((n-r).choose s:ℝ) ≤ (n:ℝ)^s := by
  have fpos : 0<(s.factorial:ℝ) := by positivity
  have cc := Nat.pow_le_choose (α:=ℝ) s (n-r)
  have near : (n-(r+s):ℕ)≤n-r+1-s := by omega
  have near' := pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le (α:=ℝ).mpr near) s
  have low : ((n-(r+s):ℕ):ℝ)^s≤s.factorial*((n-r).choose s:ℝ) :=
    near'.trans (by simpa [mul_comm] using (div_le_iff₀ fpos).mp cc)
  have upper := (le_div_iff₀ fpos).mp (Nat.choose_le_pow_div (α:=ℝ) s (n-r))
  have absbound := abs_pow_sub_pow_le (n:ℝ) ((n-(r+s):ℕ):ℝ) s
  have le : ((n-(r+s):ℕ):ℝ)≤(n:ℝ) := Nat.cast_le.mpr (Nat.sub_le ..)
  have delta : (n:ℝ)-((n-(r+s):ℕ):ℝ)=(r+s:ℕ) := by rw [Nat.cast_sub enough];ring
  simp only [Nat.abs_cast, max_eq_left le,delta] at absbound
  refine ⟨by linarith only [le_abs_self ((n:ℝ)^s-((n-(r+s):ℕ):ℝ)^s),absbound,low],?_⟩
  rw [mul_comm]
  exact upper.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le ..)) s)

end DesignThresholds.Process
