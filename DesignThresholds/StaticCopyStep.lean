module

public import DesignThresholds.PartitePhysicalCopies
public import DesignThresholds.StaticPlacement

@[expose] public section

/-! The physical placement for a signed copy in Appendix A. Each call has
one underlying root, while the previously installed physical faces share
the same saturation budgets. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset Replacement PartiteLift Template.Copies
open scoped Classical
variable {q n h : ℕ}

def fullHost (q n : ℕ) : Set (Physical q n) := {S | S∈partite q n S.card}

theorem full_lowerHost (q r n : ℕ) : LowerHost q r n 0 (fullHost q n) where
  empty := by simp [fullHost]
  down := fun S hs T sub => mem_partite.mpr ⟨rfl,card_image_of_injOn ((injOn_of_card_image_eq (mem_partite.mp hs).2).mono sub)⟩
  legal := fun _ hs => hs
  missing := by
    intro T _ _ i _
    suffices Robust.missing (fullHost q n) (partite q n) T (Bulk.Partite.part n i)=∅ by simp [this]
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨_,off,leg,bad⟩ := mem_filter.mp hv
    exact bad (show insert v T∈partite q n (insert v T).card by simpa [card_insert_of_notMem off] using leg)

def copyWidth (q r : ℕ) := (q.choose r)^2

def signUnit (b : Bool) : ℤ := if b then 1 else -1

theorem static_copy (root : Physical q n) (rank : root∈partite q n (h+1)) (b : Bool)
    (W forbidden : Finset (Physical q n)) {n₀ : ℕ} {B : ℕ→ℝ} {M a ε δ₀ ε₀ : ℝ}
    (cal : PlacementCalibration (h+1) (copyWidth q (h+1)*2^(h+1)) (2*(h+1)+q*(2^q+1)) (copyWidth q (h+1)) M a B δ₀ ε₀ n₀)
    (rq : h+1<q) (hn : n₀≤n) (ep : 0<ε) (small : ε≤ε₀) (ap : 0≤a)
    (ban : ∀ C∈partite q n h,(degree forbidden C:ℝ)≤a*ε*n)
    (sizes : ∀e∈W,e∈partite q n (h+1)) (load : ∀C : Physical q n,C.card≤h → (degree W C:ℝ)≤B C.card*ε*(n:ℝ)^(h+1-C.card)) :
    ∃ J : Finset (Physical q n),J⊆partite q n (h+1) ∧ J.card≤copyWidth q (h+1) ∧
      (fun e => indicator J e-signUnit b*indicator {root} e)∈balancedGroup q (h+1) n ∧
      Disjoint J forbidden ∧ Disjoint J W ∧ ∀e∈J,∀ C⊆e,C.card≤h → ¬C⊆root →
        (degree W C:ℝ)<B C.card*ε*(n:ℝ)^(h+1-C.card)/2 := by
  let A := root.image Prod.fst
  let z := Finsupp.single root (signUnit b)
  have nz : signUnit b≠0 := by cases b <;> decide
  have supp : z.support={root} := Finsupp.support_single _ nz
  have coeff (e : Physical q n) : z e=signUnit b*indicator {root} e := by
    by_cases eq : root=e <;> simp [z,indicator,eq,Ne.symm]
  have budget : mass z≤1 := by
    rw [mass_on z (show z.support⊆{root} from supp.le)]
    cases b <;> simp [z,signUnit]
  obtain ⟨J,legal,size,balance,safe⟩ := physical_copies A (mem_partite.mp rank).2 z root (fullHost q n) id W forbidden
    cal rq hn ep small cal.good_pos.le ap
    (w:=1) (by rw [(mem_partite.mp rank).1];omega) (by simp [copyWidth]) (full_lowerHost q (h+1) n)
    (fun T ht sz => by simpa only [zero_add] using ban T (sz ▸ ht))
    (fun e he => (mem_partite.mp (sizes e he)).1) load budget
    (fun e he => by rw [supp,mem_singleton] at he;subst e;exact physical_typed rank)
    (fun e he => by rw [supp,mem_singleton] at he;subst e;intro C inc;exact
      (full_lowerHost q (h+1) n).down root (by simpa only [(mem_partite.mp rank).1,fullHost,Set.mem_setOf_eq] using rank) C inc.subset)
    (fun e he C sub _ miss => by rw [supp,mem_singleton] at he;exact (miss (he ▸ sub)).elim)
  refine ⟨J,legal,by simpa [copyWidth] using size,?_,disjoint_left.mpr (fun e he => (safe e he).2.1),?_,?_⟩
  · simpa only [coeff] using balance
  · exact disjoint_left.mpr (fun e he => by simpa using (safe e he).2.2.1)
  · intro e he C sub sz miss;exact (safe e he).2.2.2.2 C sub sz miss

end DesignThresholds.PartiteList
