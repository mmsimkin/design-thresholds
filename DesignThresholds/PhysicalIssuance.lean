module

public import DesignThresholds.BatchDiscard

@[expose] public section

/-! Issuance accounting counts every reissue under a new generation. -/
noncomputable section
namespace DesignThresholds.Template.TopPlacement
open Finset

/-- The two ticket lists of each newly filled absorber. Equal physical blocks
in opposite states or in different absorbers have distinct identifiers. -/
def issue {n : ℕ} (vacant : Finset (Site n)) (on off : Site n→Finset (Site n)) : Finset (Ticket n) :=
  vacant.biUnion fun i => (on i).image (fun t => (i,true,t)) ∪ (off i).image (fun t => (i,false,t))

@[simp] theorem mem_issue {n : ℕ} (vacant : Finset (Site n)) (on off : Site n→Finset (Site n))
    (i : Site n) (b : Bool) (t : Site n) :
    (i,b,t)∈issue vacant on off ↔ i∈vacant ∧ t∈(if b then on i else off i) := by
  cases b <;> simp [issue,mem_biUnion,mem_image,and_comm,and_assoc,and_left_comm]

theorem issue_le {n a : ℕ} (vacant : Finset (Site n)) (on off : Site n→Finset (Site n))
    (short : ∀ i∈vacant, (on i).card≤a ∧ (off i).card≤a) :
    (issue vacant on off).card ≤ vacant.card*(2*a) := by
  apply card_biUnion_le_card_mul
  intro i hi
  apply (card_union_le ..).trans
  have s := short i hi
  exact (Nat.add_le_add (card_image_le.trans s.1) (card_image_le.trans s.2)).trans_eq (two_mul a).symm

/-- This is the literal set of new, time-stamped tickets at a prefix. A
physical block removed and subsequently issued is counted again. -/
def generations {n : ℕ} (count : ℕ) (issued : ℕ → Finset (Ticket n)) :=
  (range count).biUnion (fun j => (issued j).image (Prod.mk j))

theorem card_generations {n : ℕ} (count : ℕ) (issued : ℕ→Finset (Ticket n)) :
    (generations count issued).card = ∑ j∈range count, (issued j).card := by
  rw [generations,card_biUnion]
  · exact sum_congr rfl (fun i _ => card_image_of_injective _ (Prod.mk_right_injective i))
  · intro i _ j _ ne
    exact disjoint_left.mpr fun x hx hy => by
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      obtain ⟨b,_,eq⟩ := mem_image.mp hy
      exact ne (congrArg Prod.fst eq).symm

/-- Refill only the newly vacant records. A surviving eligible site cannot
acquire new tickets before its next deletion. -/
theorem reissue_cost {n q h M a b : ℕ} {K R G ε : ℝ} (hK : 0≤K) (hR : 0≤R) (hε : 0≤ε)
    (rq : h≤q) {good : Site n→Prop} {P : Site n→Signed.Weights (Fin n)} {W : Site n→Site n}
    (hier : Signed.PhysicalHierarchy n h M K good P W) (used after drops retired : Finset (Site n))
    (shrinks : after⊆used) (all on off newOn newOff : Site n→Finset (Site n)) (tickets : Finset (Ticket n))
    (rank : used⊆ordinary n q) (ridge : ∀ S : Site n, S.card=h → (degree used S:ℝ)≤R*ε*n)
    (birth : ∀ i d t, (i,d,t)∈tickets ↔ i∈used ∧ t∈(if d then on i else off i))
    (dec : ∀ i∈used, RefinedAbsorption.IsDecomposition q (h+1) (all i) (on i))
    (low : ∀ C∈drops, ((tickets.filter (fun t => C⊆t.2.2)).card:ℝ)≤G*ε*(n:ℝ)^(h+1-C.card))
    (high : ∀ f∈retired, (tickets.filter (fun t => f⊆t.2.2)).card≤b)
    (width : ∀ i∈after, (newOn i).card≤a ∧ (newOff i).card≤a) :
    let hits := batchHits P h used all drops retired
    let renew := after \ (used \ hits)
    ((issue renew newOn newOff).card:ℝ) ≤
      (2*a:ℕ)*(((∑ C∈drops, (((h+1:ℕ)*K*R+G)*ε*(n:ℝ)^(h+1-C.card)))) + retired.card*b) := by
  classical
  let hits := batchHits P h used all drops retired
  let renew := after \ (used \ hits)
  have incl : renew ⊆ hits := by
    intro i hi
    have m := mem_sdiff.mp hi
    exact Classical.byContradiction fun out => m.2 (mem_sdiff.mpr ⟨shrinks m.1,out⟩)
  have fresh := issue_le renew newOn newOff (fun i hi => width i (mem_sdiff.mp hi).1)
  have count := Nat.cast_le (α:=ℝ).mpr (fresh.trans (Nat.mul_le_mul_right (2*a) (card_le_card incl)))
  rw [Nat.cast_mul,mul_comm] at count
  exact count.trans (mul_le_mul_of_nonneg_left
    (batch_cost hK hR hε rq hier used drops retired all on off tickets rank ridge birth dec low high)
    (Nat.cast_nonneg _))

/-- Sum the concrete batch estimates for the prefix requested. The totals
on the right count explicitly deleted sets in every batch, by their rank. -/
theorem prefix_generations {n r : ℕ} (count : ℕ) (start : Finset (Ticket n)) (issued : ℕ→Finset (Ticket n))
    (drops retired : ℕ→Finset (Site n)) (c d ε : ℝ) (initial : (start.card:ℝ)≤c*ε*(n:ℝ)^r)
    (size : ∀ j<count, ∀ C∈drops j, C.card<r)
    (step : ∀ j<count, ((issued j).card:ℝ) ≤
      (∑ C∈drops j, c*ε*(n:ℝ)^(r-C.card)) + (retired j).card*d) :
    (start.card:ℝ)+(generations count issued).card ≤
      c*ε*(n:ℝ)^r + ∑ k∈range r,
        ((∑ j∈range count, ((drops j).filter (fun C => C.card=k)).card : ℕ):ℝ) * (c*ε*(n:ℝ)^(r-k)) +
      ((∑ j∈range count, (retired j).card : ℕ):ℝ)*d := by
  classical
  have level (j) (hj : j∈range count) :
      (∑ C∈drops j, c*ε*(n:ℝ)^(r-C.card)) =
      ∑ k∈range r, (((drops j).filter (fun C => C.card=k)).card:ℝ)*(c*ε*(n:ℝ)^(r-k)) := by
    rw [←sum_fiberwise_of_maps_to (t:=range r) (g:=Finset.card) (fun C hc => mem_range.mpr (size j (mem_range.mp hj) C hc))
      (fun C => c*ε*(n:ℝ)^(r-C.card))]
    apply sum_congr rfl
    intro k _
    calc
      _ = ∑ _C∈(drops j).filter (fun C => C.card=k), c*ε*(n:ℝ)^(r-k) :=
        sum_congr rfl (fun C hc => by rw [(mem_filter.mp hc).2])
      _ = _ := by simp
  rw [card_generations,Nat.cast_sum]
  refine (add_le_add initial (sum_le_sum (fun j hj => step j (mem_range.mp hj)))).trans_eq ?_
  rw [sum_add_distrib,sum_congr rfl level,sum_comm,←add_assoc]
  simp only [Nat.cast_sum,sum_mul]

end DesignThresholds.Template.TopPlacement
