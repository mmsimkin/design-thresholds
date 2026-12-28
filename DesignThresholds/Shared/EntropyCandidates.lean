module

public import DesignThresholds.Shared.GreedyDrift
public import DesignThresholds.Shared.Extraction
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

/-! The nonexceptional candidates, their distinct blocking slots and their exact
finite-priority availability counts in the entropy argument of Lemma 6. -/
namespace DesignThresholds.Shared.Entropy
variable {E V : Type*} [DecidableEq E] [DecidableEq V] (bd : E → Finset V)

/-- A candidate meeting one matching edge twice can have fewer independent blockers. -/
def exceptional (host M : Finset E) := host.filter fun e => ∃ t ∈ M, 2 ≤ (bd e ∩ bd t).card

/-- Sum the codegree bound over pairs in each matching edge. -/
theorem exceptional_count {host M : Finset E} {d c : ℕ} (hd : ∀ t ∈ M, (bd t).card = d)
    (codeg : ∀ v w, v ≠ w → (Greedy.through bd host v ∩ Greedy.through bd host w).card ≤ c) :
    (exceptional bd host M).card ≤ M.card * (d.choose 2 * c) := by
  classical
  let load := fun P : Finset V => host.filter (fun e => P ⊆ bd e)
  let offenders := fun t => ((bd t).powersetCard 2).biUnion load
  have hsub : exceptional bd host M ⊆ M.biUnion offenders := by
    intro e he
    obtain ⟨hhost,t,ht,htwo⟩ := Finset.mem_filter.mp he
    obtain ⟨P, hp, hcard⟩ := Finset.exists_subset_card_eq htwo
    have hp' : P ∈ (bd t).powersetCard 2 := Finset.mem_powersetCard.mpr ⟨hp.trans Finset.inter_subset_right,hcard⟩
    exact Finset.mem_biUnion.mpr ⟨t,ht,Finset.mem_biUnion.mpr ⟨P,hp',Finset.mem_filter.mpr
      ⟨hhost,hp.trans Finset.inter_subset_left⟩⟩⟩
  have hpairs (P : Finset V) (hp : P.card = 2) : (load P).card ≤ c := by
    obtain ⟨v,w,hdiff,rfl⟩ := Finset.card_eq_two.mp hp
    have h : load {v,w} = Greedy.through bd host v ∩ Greedy.through bd host w := by
      ext e
      simp [load, Greedy.through, Finset.insert_subset_iff, and_assoc, and_left_comm]
    rw [h]
    exact codeg v w hdiff
  apply (Finset.card_le_card hsub).trans (Finset.card_biUnion_le_card_mul M offenders _ ?_)
  intro t ht
  have h := Finset.card_biUnion_le_card_mul ((bd t).powersetCard 2) load c
    (fun P hp => hpairs P (Finset.mem_powersetCard.mp hp).2)
  simpa [offenders, Finset.card_powersetCard, hd t ht] using h

omit [DecidableEq E] in
/-- A nonexceptional candidate supported on the common covered set has a distinct
blocking matching edge for every one of its vertices. -/
theorem distinct_blockers {host M : Finset E} {e : E} (he : e ∈ host)
    (hn : e ∉ exceptional bd host M) (covered_e : bd e ⊆ covered bd M) :
    ∃ block : ↥(bd e) → ↥M, Function.Injective block ∧
      ∀ x, x.val ∈ bd (block x).val := by
  classical
  have pick (x : bd e) : ∃ t ∈ M, x.val ∈ bd t := (mem_covered bd).mp (covered_e x.prop)
  choose f hf hinc using pick
  refine ⟨fun x => ⟨f x,hf x⟩, ?_, hinc⟩
  intro x y hxy
  have hte : f x = f y := congrArg Subtype.val hxy
  by_contra hne
  have hd : x.val ≠ y.val := fun h => hne (Subtype.ext h)
  have hpair : {x.val, y.val} ⊆ bd e ∩ bd (f x) := by
    refine Finset.insert_subset (Finset.mem_inter.mpr ⟨x.prop,hinc x⟩) ?_
    exact Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨y.prop,hte.symm ▸ hinc y⟩)
  exact hn (Finset.mem_filter.mpr ⟨he,f x,hf x,
    by simpa [Finset.card_pair hd] using Finset.card_le_card hpair⟩)

/-- The necessary availability test just before the current slot is revealed. -/
def Available {I : Type*} {α : Type*} [Preorder α] (slot : E → I) (π : I → α)
    (M : Finset E) (e : E) := ∀ t ∈ M, π (slot e) < π (slot t) → Disjoint (bd e) (bd t)

/-- For a nonexceptional candidate the test reduces exactly to d−1 distinct
other slot priorities. The representation uses a vertex for each distinguished slot. -/
theorem availability_blockers {I : Type*} [DecidableEq I] (slot : E → I) (vertex : I → V)
    {host M : Finset E} {e : E} (he : e ∈ host) (hm : Matching bd M)
    (hn : e ∉ exceptional bd host M) (covered_e : bd e ⊆ covered bd M)
    (slot_mem : ∀ t ∈ host ∪ M, vertex (slot t) ∈ bd t)
    (one_slot : ∀ t ∈ M, vertex (slot e) ∈ bd t → slot t = slot e) :
    ∃ B : Finset I, B ⊆ M.image slot ∧ slot e ∉ B ∧ B.card = (bd e).card-1 ∧
      ∀ (π : I → ℕ), Available bd slot π M e ↔ ∀ i ∈ B, π i ≤ π (slot e) := by
  classical
  obtain ⟨block, inj, hinc⟩ := distinct_blockers bd he hn covered_e
  let root : bd e := ⟨vertex (slot e), slot_mem e (Finset.mem_union_left _ he)⟩
  let key (x : bd e) := slot (block x).val
  have hroot : key root = slot e := one_slot _ (block root).prop (hinc root)
  have hinj : Function.Injective key := by
    intro x y h
    apply inj
    apply Subtype.ext
    have hy := slot_mem _ (Finset.mem_union_right host (block y).prop)
    have hx := slot_mem _ (Finset.mem_union_right host (block x).prop)
    change slot (block x).val = slot (block y).val at h
    rw [← h] at hy
    exact hm (block x).prop (block y).prop hx hy
  let rest := (Finset.univ : Finset (bd e)).erase root
  let B := rest.image key
  have hsub : B ⊆ M.image slot := by
    intro i hi
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_image_of_mem _ (block x).prop
  refine ⟨B,hsub, ?_, ?_, ?_⟩
  · intro hi
    obtain ⟨x,hx,h⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_erase.mp hx).1 (hinj (h.trans hroot.symm))
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  · intro π
    constructor
    · intro hav i hi
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hi
      by_contra! hlt
      exact Finset.disjoint_left.mp (hav _ (block x).prop hlt) x.prop (hinc x)
    · intro hb t ht hlt
      refine Finset.disjoint_left.mpr fun v hv hvt => ?_
      let x : bd e := ⟨v,hv⟩
      have heq : (block x).val = t := hm (block x).prop ht (hinc x) hvt
      have hg : key x = slot t := congrArg slot heq
      have hxr : x ≠ root := fun h => (ne_of_lt hlt)
        (congrArg π (hroot.symm.trans (h ▸ hg)))
      have hxB : key x ∈ B := Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hxr,Finset.mem_univ _⟩)
      exact (not_le_of_gt hlt) (hg ▸ hb _ hxB)


variable {I : Type*} [Fintype I] [DecidableEq I]

/-- At a prescribed priority of i, every one of b other distinct slots must be
in its lower priority interval. All other coordinates are unrestricted. -/
theorem priority_count {L : ℕ} (j : Fin L) (i : I) (B : Finset I) (hi : i ∉ B) :
    ((Finset.univ : Finset (I → Fin L)).filter (fun π => π i = j ∧ ∀ x ∈ B, π x ≤ j)).card =
      (j.val+1)^B.card * L^(Fintype.card I - (B.card+1)) := by
  classical
  let opts (x : I) : Finset (Fin L) := if x = i then {j} else
      if x ∈ B then Finset.Iic j else Finset.univ
  have hset : ((Finset.univ : Finset (I → Fin L)).filter
      (fun π => π i = j ∧ ∀ x ∈ B, π x ≤ j)) = Fintype.piFinset opts := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hj, hb⟩ x
      by_cases hx : x = i
      · subst x; simp [opts, hj]
      · by_cases hxb : x ∈ B <;> simp [opts, *]
    · intro h
      refine ⟨by simpa [opts] using h i, ?_⟩
      intro x hx
      have hxi : x ≠ i := fun e => hi (e ▸ hx)
      simpa [opts, hxi, hx] using h x
  rw [hset, Fintype.card_piFinset]
  have hprod : ∏ x ∈ B, (opts x).card = (j.val+1)^B.card := by
    calc
      _ = ∏ _x ∈ B, (j.val+1) := Finset.prod_congr rfl fun x hx => by
        have hxi : x ≠ i := fun e => hi (e ▸ hx)
        simp [opts, hxi, hx, Fin.card_Iic]
      _ = _ := Finset.prod_const _
  let rest := (Finset.univ : Finset I) \ insert i B
  have hrest : ∏ x ∈ rest, (opts x).card = L^rest.card := by
    calc
      _ = ∏ _x ∈ rest, L := Finset.prod_congr rfl fun x hx => by
        have hn := (Finset.mem_sdiff.mp hx).2
        simp only [Finset.mem_insert, not_or] at hn
        simp [opts, hn.1, hn.2]
      _ = _ := Finset.prod_const _
  have hwhole := Finset.union_sdiff_of_subset (Finset.subset_univ (insert i B))
  change insert i B ∪ rest = Finset.univ at hwhole
  rw [← hwhole, Finset.prod_union Finset.disjoint_sdiff, Finset.prod_insert hi, hprod, hrest]
  simp [opts, rest, Finset.card_sdiff_of_subset, Finset.card_insert_of_notMem hi]

end DesignThresholds.Shared.Entropy
