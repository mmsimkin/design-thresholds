module

public import DesignThresholds.DeletedExtensions
public import DesignThresholds.Robust

@[expose] public section

/-! Initial minimal holes and the persistent one-step degree bound in §8. -/
noncomputable section
namespace DesignThresholds.Cascade
variable {V : Type*} [Fintype V] [DecidableEq V]

def initialHoles (ambient : ℕ → Finset (Finset V)) (O : Set (Finset V)) (r : ℕ) :
    Finset (Finset V) := by
  classical
  exact Finset.univ.filter fun S => S.card < r ∧ S ∈ ambient S.card ∧ S ∉ O ∧ Robust.GoodFace O S

/-- For ambient lower sets, the initial record list represents exactly the input complex. -/
theorem initial_survives {ambient : ℕ → Finset (Finset V)} {O : Set (Finset V)} {r : ℕ}
    (down : ∀ I ∈ O, ∀ T ⊆ I, T ∈ O)
    {S : Finset V} (rank : S.card < r) (legal : ∀ T ⊆ S, T ∈ ambient T.card) :
    Survives (initialHoles ambient O r) S ↔ S ∈ O := by
  classical
  constructor
  · intro live
    by_contra hb
    obtain ⟨T,sub,bad,minimal⟩ := minimal_hole O hb
    exact live T (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.card_le_card sub).trans_lt rank,legal T sub,bad,minimal⟩) sub
  · intro good T ht sub
    exact (Finset.mem_filter.mp ht).2.2.2.1 (down S good T sub)

/-- At a ridge of any lower level, every incident minimal hole contributes a missing
vertex in an available class. If the ridge itself is bad it has no incident minimal holes. -/
theorem initial_hole_load {ambient : ℕ → Finset (Finset V)} {classes : Finset (Finset V)}
    {q r lam n : ℕ} {ζ : ℝ} {O : Set (Finset V)} {m : Finset V → ℕ} {Z : Finset (Finset V)}
    (data : Robust.Instance ambient classes q r lam n ζ O m Z)
    (cover : ∀ v : V, ∃ L ∈ classes, v ∈ L) (hζ : 0 ≤ ζ) (S : Finset V) :
    (((initialHoles ambient O r).filter (fun T => T.card = S.card+1 ∧ S ⊆ T)).card:ℝ) ≤
      classes.card*(ζ*n) := by
  classical
  let targets := (initialHoles ambient O r).filter (fun T => T.card = S.card+1 ∧ S ⊆ T)
  by_cases empty : targets = ∅
  · change (targets.card:ℝ) ≤ _
    rw [empty]; simp; positivity
  obtain ⟨R,hR⟩ := Finset.ne_empty_iff_nonempty.mp empty
  obtain ⟨hR,hc,sR⟩ := Finset.mem_filter.mp hR
  obtain ⟨hr,_,_,good⟩ := (Finset.mem_filter.mp hR).2
  have sGood : S ∈ O := good S (Finset.ssubset_iff_subset_ne.mpr ⟨sR,by intro eq; rw [eq] at hc; omega⟩)
  have budget := data.extensions S sGood (by omega)
  let miss := classes.biUnion (Robust.missing O ambient S)
  have sub : targets ⊆ miss.image (fun v => insert v S) := by
    intro T ht
    obtain ⟨ht,sz,sT⟩ := Finset.mem_filter.mp ht
    obtain ⟨_,legal,bad,_⟩ := (Finset.mem_filter.mp ht).2
    have single : (T \ S).card = 1 := by rw [Finset.card_sdiff_of_subset sT,sz]; omega
    obtain ⟨v,eq⟩ := Finset.card_eq_one.mp single
    have hdiff : v ∈ T \ S := eq ▸ Finset.mem_singleton_self v
    have insertEq : insert v S = T := by
      simpa [eq,Finset.union_comm] using Finset.union_sdiff_of_subset sT
    obtain ⟨L,hL,hv⟩ := cover v
    apply Finset.mem_image.mpr ⟨v,Finset.mem_biUnion.mpr ⟨L,hL,?_⟩,insertEq⟩
    exact Finset.mem_filter.mpr ⟨hv,(Finset.mem_sdiff.mp hdiff).2,insertEq.symm ▸ (sz ▸ legal),insertEq.symm ▸ bad⟩
  have count := (Finset.card_le_card sub).trans (Finset.card_image_le.trans (Finset.card_biUnion_le ..))
  change (targets.card:ℝ) ≤ _
  calc
    _ ≤ ((∑ L ∈ classes, (Robust.missing O ambient S L).card:ℕ):ℝ) := Nat.cast_le.mpr count
    _ ≤ ∑ _L ∈ classes, ζ*n := by rw [Nat.cast_sum]; exact Finset.sum_le_sum budget
    _ = _ := by simp [nsmul_eq_mul]

/-- Individual lower records persist after cancellation or deletion of a smaller set. -/
def extensionLoad (records : Finset (Finset V)) (T : Finset V) :=
  ((records.filter (fun R => R.card = T.card+1 ∧ T ⊆ R)).card : ℝ)

omit [Fintype V] in
/-- A prefix of individual deletions. The policy tests each affected parent before the
insertion. Only parents of the new record whose size is exactly one smaller count. -/
inductive LowerRecordRun (initial : Finset (Finset V)) (cap : ℝ) : Finset (Finset V) → Prop
  | start : LowerRecordRun initial cap initial
  | add {records} (S : Finset V) : LowerRecordRun initial cap records →
      (∀ T ⊆ S, T.card+1 = S.card → extensionLoad records T ≤ cap) →
      LowerRecordRun initial cap (insert S records)

omit [Fintype V] in
/-- The priority check gives cap+1 at every time, including at sets no longer live. -/
theorem LowerRecordRun.load_bound {initial records : Finset (Finset V)} {cap : ℝ}
    (run : LowerRecordRun initial cap records) (start : ∀ T, extensionLoad initial T ≤ cap+1) :
    ∀ T, extensionLoad records T ≤ cap+1 := by
  induction run with
  | start => exact start
  | @add R S _ test ih =>
    intro T
    classical
    by_cases hit : S.card = T.card+1 ∧ T ⊆ S
    · have hs := test T hit.2 hit.1.symm
      unfold extensionLoad at *
      rw [Finset.filter_insert,ite_eq_left hit]
      exact (show ((insert S (R.filter (fun X => X.card=T.card+1 ∧ T ⊆ X))).card:ℝ) ≤
        (R.filter (fun X => X.card=T.card+1 ∧ T ⊆ X)).card+1 by
          exact_mod_cast (Finset.card_insert_le ..)).trans (by linarith only [hs])
    · simpa [extensionLoad,Finset.filter_insert,hit] using ih T

end DesignThresholds.Cascade
