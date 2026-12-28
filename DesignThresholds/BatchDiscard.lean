module

public import DesignThresholds.DiscardCharges
public import DesignThresholds.AbsorberRepair

@[expose] public section

/-! Batch discards and replacement costs for concrete ordinary template records. -/
noncomputable section
namespace DesignThresholds.Template.TopPlacement
open Signed Shared RefinedAbsorption Finset

/-- A lower deletion hits its dependent signed rows, as well as any physical
face of the piece. Retiring a face only tests the physical piece. -/
def batchHits {n : ℕ} (P : Site n→Weights (Fin n)) (h : ℕ) (used : Finset (Site n))
    (rootExtra : Site n→Finset (Site n)) (drops retired : Finset (Site n)) :=
  drops.biUnion (fun C => affectedLower P h used C ∪ affectedTop used rootExtra C) ∪
    retired.biUnion (affectedTop used rootExtra)

private theorem disjoint_tests {n : ℕ} {used : Finset (Site n)} {all : Site n → Finset (Site n)} {C t : Site n}
    (ht : t∈used) : t∉affectedTop used all C ↔ ∀ f∈all t, ¬C⊆f := by
  simp [affectedTop,ht,star,Finset.Nonempty]

/-- Surviving candidates have unchanged dependencies at every lower rank,
and none of their current copy or additional faces is hit directly. -/
theorem survives_batch {n h M : ℕ} {P : Site n→Weights (Fin n)} {K : ℝ}
    {good : Site n→Prop} {W : Site n→Site n} (hier : PhysicalHierarchy n h M K good P W)
    (used drops retired : Finset (Site n)) (all : Site n→Finset (Site n)) {t : Site n} (ht : t∈used) :
    t∉batchHits P h used all drops retired ↔
      (∀ S⊆t, S.card≤h → ∀ f, P S f ≠ 0 → ∀ C∈drops, ¬C⊆f) ∧
      (∀ f∈all t, ∀ C∈drops∪retired, ¬C⊆f) := by
  classical
  constructor
  · intro survive
    constructor
    · intro S st size f nz C hd cf
      exact survive (mem_union_left _ (mem_biUnion.mpr ⟨C,hd,mem_union_left _
        (mem_affectedLower.mpr ⟨ht,S,st,size,f,(hier.valid _ size _ nz).1,nz,cf⟩)⟩))
    · intro f hf C hc cf
      have hit : t∈affectedTop used all C := mem_filter.mpr ⟨ht,⟨f,mem_filter.mpr ⟨hf,cf⟩⟩⟩
      rcases mem_union.mp hc with d|r
      · exact survive (mem_union_left _ (mem_biUnion.mpr ⟨C,d,mem_union_right _ hit⟩))
      · exact survive (mem_union_right _ (mem_biUnion.mpr ⟨C,r,hit⟩))
  · rintro ⟨lower,top⟩ hits
    rcases mem_union.mp hits with hd|hr
    · obtain ⟨C,cd,hit⟩ := mem_biUnion.mp hd
      rcases mem_union.mp hit with lo|hi
      · obtain ⟨_,S,st,sz,f,_,nz,cf⟩ := mem_affectedLower.mp lo
        exact lower S st sz f nz C cd cf
      · exact (disjoint_tests ht).mpr (fun f hf => top f hf C (mem_union_left _ cd)) hi
    · obtain ⟨C,cr,hit⟩ := mem_biUnion.mp hr
      exact (disjoint_tests ht).mpr (fun f hf => top f hf C (mem_union_right _ cr)) hit

/-- The cardinality of the actual discarded absorber list is bounded before
selecting any replacements. Each single-face retirement has constant cost. -/
theorem batch_cost {n q h M b : ℕ} {K R G ε : ℝ} (hK : 0≤K) (hR : 0≤R) (hε : 0≤ε)
    (rq : h≤q) {good : Site n→Prop} {P : Site n→Weights (Fin n)} {W : Site n→Site n}
    (hier : PhysicalHierarchy n h M K good P W) (used drops retired : Finset (Site n))
    (all on off : Site n→Finset (Site n)) (tickets : Finset (Ticket n))
    (rank : used⊆ordinary n q) (ridge : ∀ S : Site n, S.card=h → (degree used S:ℝ)≤R*ε*n)
    (birth : ∀ i d t, (i,d,t)∈tickets ↔ i∈used ∧ t∈(if d then on i else off i))
    (decomp : ∀ i∈used, IsDecomposition q (h+1) (all i) (on i))
    (low : ∀ C∈drops, ((tickets.filter (fun t => C⊆t.2.2)).card:ℝ)≤G*ε*(n:ℝ)^(h+1-C.card))
    (high : ∀ f∈retired, (tickets.filter (fun t => f⊆t.2.2)).card≤b) :
    ((batchHits P h used all drops retired).card:ℝ) ≤
      (∑ C∈drops, (((h+1:ℕ)*K*R+G)*ε*(n:ℝ)^(h+1-C.card))) + retired.card*b := by
  classical
  let lower (C : Site n) := affectedLower P h used C ∪ affectedTop used all C
  let upper := affectedTop used all
  have trueTop (C) := affectedTop_cost used all on off tickets decomp birth C
  have cost (C) (hd : C∈drops) :
      ((lower C).card:ℝ)≤(((h+1:ℕ)*K*R+G)*ε*(n:ℝ)^(h+1-C.card)) := by
    have l := affectedLower_cost hK hR hε rq hier used rank ridge C
    have u := (Nat.cast_le (α:=ℝ).mpr (trueTop C)).trans (low C hd)
    have bound := Nat.cast_le (α:=ℝ).mpr (card_union_le (affectedLower P h used C) (upper C))
    rw [Nat.cast_add] at bound
    exact bound.trans ((add_le_add l u).trans_eq (by ring))
  have allLower := Nat.cast_le (α:=ℝ).mpr (card_biUnion_le (s:=drops) (t:=lower))
  rw [Nat.cast_sum] at allLower
  have allUpper := card_biUnion_le_card_mul retired upper b fun C hc => (trueTop C).trans (high C hc)
  have both := Nat.cast_le (α:=ℝ).mpr (card_union_le (drops.biUnion lower) (retired.biUnion upper))
  rw [Nat.cast_add] at both
  exact both.trans (add_le_add (allLower.trans (sum_le_sum cost)) (by exact_mod_cast allUpper))

/-- Any candidate that loses a required actual reserve face has been
discarded by the same tests. An unaffected candidate remains eligible. -/
theorem eligible_after_batch {n h : ℕ} (P : Site n→Weights (Fin n)) (X live blocks : Finset (Site n))
    (J extra : Site n→Finset (Site n)) (drops retired : Finset (Site n))
    (identity : ∀ f∈live, J f={f}) :
    let used := eligible blocks (powersetCard (h+1)) X live
    let all := fun t => piece (h+1) J t ∪ extra t
    let live' := live.filter (fun f => (∀ C∈drops, ¬C⊆f) ∧ f∉retired)
    used \ batchHits P h used all drops retired ⊆ eligible blocks (powersetCard (h+1)) X live' := by
  classical
  intro used all live' t ht
  obtain ⟨was,safe⟩ := mem_sdiff.mp ht
  obtain ⟨tb,old⟩ := mem_filter.mp was
  refine mem_filter.mpr ⟨tb,?_⟩
  intro f hf
  have fl := old hf
  have fr := (mem_inter.mp hf).1
  have copy : f∈all t := mem_union_left _ (mem_biUnion.mpr ⟨f,fr,by simp [identity _ fl]⟩)
  have hit (C) (cf : C⊆f) : t∈affectedTop used all C := mem_filter.mpr ⟨was,⟨f,mem_filter.mpr ⟨copy,cf⟩⟩⟩
  refine mem_filter.mpr ⟨fl,fun C hd cf => safe (mem_union_left _
    (mem_biUnion.mpr ⟨C,hd,mem_union_right _ (hit C cf)⟩)),?_⟩
  intro retiredFace
  exact safe (mem_union_right _ (mem_biUnion.mpr ⟨f,retiredFace,hit f (Subset.rfl)⟩))

end DesignThresholds.Template.TopPlacement
