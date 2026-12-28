module

public import DesignThresholds.SparseLinksInduction

@[expose] public section

/-! Appendix A, Lemma 14. Quantitative signed filling lists on a common
linearly sized enlarged alphabet in every part. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset Filter
open scoped Classical

/-- The number of fresh labels per part is at most (r+1)n, and the face
exponent is 3r−1. Both are independent of the tolerance, capacity peak,
and order. -/
theorem sparse_law (s q : ℕ) (room : s<q) : SparseLaw q (s+1) (s+2) (3*s+2) := by
  induction s generalizing q with
  | zero => exact sparse_of_stages room (by decide : 0<1) (stage_zero q)
  | succ h ih =>
    have old : SparseLaw (q-1) (h+1) (h+2) (3*h+2) := ih (q-1) (by omega)
    have step := stage_succ room (by omega : 0<h+2) old
    convert sparse_of_stages room (by omega : 0<(3*h+2)+2) step using 1

variable {ι V F : Type} [Fintype ι] [Fintype V] [Fintype F]

theorem SparseList.block_bound {r : ℕ} {C : Rows ι V ℕ} {L : (ι→V⊕F)→ℕ} {a b : ℝ}
    (h : SparseList r C L a b) (v : ι→V⊕F) (used : L v≠0) : (oldPlaces v).card≤r := by
  by_contra! large
  let S := oldPlaces v
  have present (j : S) : ∃ a, v j = .inl a := by
    have yes := (mem_filter.mp j.property).2
    cases eq : v j with
    | inl a => exact ⟨a,rfl⟩
    | inr b => simp [eq] at yes
  choose u hu using present
  have zero := h.old_zero S large u
  have inc : L v ≤ project S L (fun j => .inl (u j)) := by
    letI : DecidableEq (V⊕F) := Classical.decEq _
    apply single_le_sum (f := L) (fun _ _ => Nat.zero_le _)
    exact mem_filter.mpr ⟨mem_univ _,funext hu⟩
  exact used (Nat.le_zero.mp (inc.trans zero.le))

/-- For every tolerance, all sufficiently large orders work uniformly for
all capacities and finite alphabets of that order. Repeated occurrences
count with multiplicity in each of the three projection bounds. -/
theorem sparse_list (q r : ℕ) (positive : 1≤r) (room : r≤q) (ξ : ℝ) (xp : 0<ξ) :
    ∃ ε : ℝ, 0<ε ∧ ∀ K : ℕ, ∃ N : ℕ, ∀ n≥N,
      ∀ (ι V : Type) [Fintype ι] [Fintype V], Fintype.card ι=q → Fintype.card V=n →
      ∀ C : Rows ι V ℕ, RidgeCap (r-1) C (ε*n) → PeakCap r C K →
      ∃ L : (ι→V⊕Fin ((r+1)*n))→ℕ,
        Fills r (pushRows (fun _ => Sum.inl) C) L ∧
        ListDegree (r-1) L (ξ*n) ∧ ListDegree r L ((Real.log n)^(3*r-1)) ∧
        (∀ v,L v≠0 → (oldPlaces v).card≤r) ∧
        ∀ (S : Finset ι), S.card=r → ∀ u : S→V,project S L (fun j => .inl (u j))≤C S u := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
  obtain ⟨ε,ep,work⟩ := sparse_law s q (by omega) ξ xp
  refine ⟨ε,ep,fun K => ?_⟩
  obtain ⟨N,all⟩ := eventually_atTop.1 (work K)
  refine ⟨N,fun n hn ι V _ _ cq cv C cap peak => ?_⟩
  obtain ⟨L,h⟩ := all n hn ι V cq cv C cap peak
  refine ⟨L,h.fills,h.ridge_bound,?_,h.block_bound,h.old_bound⟩
  simpa only [show 3*(s+1)-1=3*s+2 by omega] using h.face_bound

end DesignThresholds.PartiteList
