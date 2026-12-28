module

public import DesignThresholds.NamedCopies
public import DesignThresholds.RealizedUnits

@[expose] public section

/-! Private signed blocks for both partitions of one ordinary integer filling. -/
noncomputable section
open scoped Classical
namespace DesignThresholds.Template.Copies
open Signed ReservePattern Finset

variable {V : Type} [DecidableEq V] {q r : ℕ}
abbrev UnitVertex (V : Type) (q : ℕ) := V ⊕ (UnitLabel V × Position q)

theorem ingredient_rank (U : Finset V) (q r : ℕ) (w : Weights V) (J : Finset (Finset V))
    (rank : J⊆U.powersetCard r) {a : UnitLabel V}
    (ha : a∈genuine J ∪ (occurrences U q w).biUnion (cell r)) : a.1∈U.powersetCard r := by
  rcases mem_union.mp ha with h|h
  · obtain ⟨f,hf,rfl⟩ := mem_image.mp h
    exact rank hf
  · obtain ⟨o,ho,ha⟩ := mem_biUnion.mp h
    obtain ⟨scope,sz⟩ := mem_powersetCard.mp ((mem_cell a.1 a.2 r o).mp ha).2
    exact mem_powersetCard.mpr ⟨scope.trans (mem_powersetCard.mp ((mem_occurs ..).mp ho).1).1,sz⟩

private theorem unit_count (U : Finset V) (q r : ℕ) (w : Weights V) :
    ((occurrences U q w).biUnion (cell r)).card ≤ mass U q w*q.choose r := by
  apply (card_biUnion_le ..).trans
  apply (sum_le_sum (g:=fun _ => q.choose r) ?_).trans_eq
  · simp [card_occurrences]
  · intro o ho
    exact card_image_le.trans_eq (by rw [card_powersetCard,(mem_powersetCard.mp ((mem_occurs ..).mp ho).1).2])

/-- Choose all labels and atoms for the genuine and copied tokens
simultaneously. Both decompositions use the same finite ambient set. -/
theorem named_units (U old : Finset V) (q r : ℕ) (w : Weights V) (J : Finset (Finset V))
    (root : Finset (Fin q)) (rank : J⊆U.powersetCard r) (hr : root∈ordinary q r) :
    ∃ c : UnitCopies U old q r w J (Function.Embedding.inl : V ↪ UnitVertex V q),
      (∀ a∈genuine J ∪ (occurrences U q w).biUnion (cell r), (c.atom a).card ≤ (q.choose r)^2) ∧
        c.ambient.card ≤ U.card + mass U q w*q.choose r*(q*(2^q+1)) := by
  classical
  let p : V ↪ UnitVertex V q := Function.Embedding.inl
  let idx := (occurrences U q w).biUnion (cell r)
  let active := genuine J ∪ idx
  let ambient : Finset (UnitVertex V q) := U.disjSum (idx ×ˢ (univ : Finset (Position q)))
  let order (f : Finset V) (h : f.card=r) : fixed root ≃ f :=
    equivOfCardEq ((card_fixed root).trans ((mem_ordinary.mp hr).trans h.symm))
  let attach (f : Finset V) (o : Occ V) (h : f.card=r) :=
    placePoint root (f,some o) f (order f h)
  let atom : UnitLabel V → Finset (Finset (UnitVertex V q))
    | (f,none) => {f.map p}
    | (f,some o) => if h : f.card=r then
        familyMap (attach f o h) (Named.gadget root r (decide (w o.1<0))) else ∅
  have tok (f : Finset V) (o : Occ V) (ho : o∈occurrences U q w) (fe : f∈o.1.powersetCard r) :
      (f,some o)∈idx := mem_biUnion.mpr ⟨o,ho,(mem_cell ..).mpr ⟨rfl,fe⟩⟩
  have copy (f : Finset V) (o : Occ V) (a : (f,some o)∈active) : (f,some o)∈idx := by
    rcases mem_union.mp a with h|h
    · obtain ⟨b,_,eq⟩ := mem_image.mp h
      cases eq
    · exact h
  have oldRank (a : UnitLabel V) (ha : a∈active) := mem_powersetCard.mp (ingredient_rank U q r w J rank ha)
  have inAmbient (f : Finset V) (o : Occ V) (mem : (f,some o)∈idx) (h : f.card=r) (v : Position q) :
      attach f o h v ∈ ambient := by
    by_cases base : v∈fixed root
    · simp only [attach,placePoint,Function.Embedding.coeFn_mk,dite_eq_left base,ambient,inl_mem_disjSum]
      exact (oldRank (f,some o) (mem_union_right _ mem)).1 ((order f h ⟨v,base⟩).property)
    · simp [attach,placePoint,base,ambient,mem]
  have privatePoint (f : Finset V) (o : Occ V) (B) (hb : B∈atom (f,some o)) (h : f.card=r) :
      ∃ v, Sum.inr ((f,some o),v) ∈ B := by
    simp only [atom,dite_eq_left h] at hb
    obtain ⟨b,named,rfl⟩ := mem_map.mp hb
    obtain ⟨v,hv,fr⟩ := Named.gadget_fresh root hr _ _ named
    exact ⟨v,mem_map.mpr ⟨v,hv,by simp [attach,placePoint,fr]⟩⟩
  have fresh (f : Finset V) (o : Occ V) (B) (hb : B∈atom (f,some o)) (h : f.card=r)
      (G : Finset V) : ¬ B ⊆ G.map p := by
    obtain ⟨v,hv⟩ := privatePoint f o B hb h
    intro sub
    obtain ⟨x,_,eq⟩ := mem_map.mp (sub hv)
    cases eq
  have mixed (f e : Finset V) (o : Occ V) (he : e.card=r) : Disjoint (atom (f,none)) (atom (e,some o)) := by
    apply disjoint_left.mpr
    intro B hb hc
    have eq := mem_singleton.mp hb
    exact fresh e o B hc he f eq.subset
  have separate (a) (ha : a∈active) (b) (hb : b∈active) (ne : a≠b) : Disjoint (atom a) (atom b) := by
    obtain ⟨f,_|o⟩ := a <;> obtain ⟨e,_|l⟩ := b
    · apply disjoint_left.mpr
      intro B hB hC
      exact ne (congrArg (fun t => (t,none)) ((map_injective p) ((mem_singleton.mp hB).symm.trans (mem_singleton.mp hC))))
    · exact mixed f e l (oldRank _ hb).2
    · exact (mixed e f o (oldRank _ ha).2).symm
    · simp only [atom,dite_eq_left (oldRank _ ha).2,dite_eq_left (oldRank _ hb).2]
      apply named_disjoint root ne
      exact Named.gadget_fresh root hr _
  have rankAll (a) (ha : a∈active) : atom a ⊆ ambient.powersetCard r := by
    obtain ⟨f,_|o⟩ := a
    · intro B hB
      obtain rfl := mem_singleton.mp hB
      exact mem_powersetCard.mpr ⟨fun x hx => by
        obtain ⟨v,hv,rfl⟩ := mem_map.mp hx
        exact inl_mem_disjSum.mpr ((oldRank _ ha).1 hv),(card_map _).trans (oldRank _ ha).2⟩
    · intro B hB
      simp only [atom,dite_eq_left (oldRank _ ha).2] at hB
      obtain ⟨b,hb,rfl⟩ := mem_map.mp hB
      exact mem_powersetCard.mpr ⟨fun x hx => by
        obtain ⟨v,_,rfl⟩ := mem_map.mp hx
        exact inAmbient f o (copy f o ha) (oldRank _ ha).2 v,(card_map _).trans (Named.gadget_rank root r _ _ hb)⟩
  have olds (a) (ha : a∈active) (B) (hb : B∈atom a) : B∩old.map p ⊆ (a.1∩old).map p := by
    intro x hx
    obtain ⟨hit,fromOld⟩ := mem_inter.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_map.mp fromOld
    apply mem_map.mpr
    refine ⟨v,mem_inter.mpr ⟨?_,hv⟩,rfl⟩
    obtain ⟨f,_|o⟩ := a
    · rw [mem_singleton.mp hb] at hit
      exact (mem_map' p).mp hit
    · simp only [atom,dite_eq_left (oldRank _ ha).2] at hb
      obtain ⟨b,_,rfl⟩ := mem_map.mp hb
      exact old_inside root _ b hit
  have bounded (f : Finset V) (o : Occ V) (sz : f.card=r) (mem : (f,some o)∈idx) :=
    placed_divisible ambient root hr (attach f o sz) (fun b _ v hv => by
      obtain ⟨x,_,rfl⟩ := mem_map.mp hv
      exact inAmbient f o mem sz x)
  have boundRoot (f : Finset V) (o : Occ V) (sz : f.card=r) :
      (fixed root).map (attach f o sz) = f.map p := root_image root _ _ _
  have plus (f) (hf : f∈U.powersetCard r) (a) (ha : a∈posSlots (occurrences U q w) w J f) :
      Divisible ambient q r (fun t => indicator (atom (f,a)) t-indicator {f.map p} t) := by
    obtain ⟨fu,sz⟩ := mem_powersetCard.mp hf
    rcases mem_union.mp ha with slot|orig
    · obtain ⟨o,ho,rfl⟩ := mem_image.mp slot
      obtain ⟨mem,through,sgn⟩ := mem_filter.mp ho
      have good := (bounded f o sz (tok f o mem (mem_powersetCard.mpr ⟨through,sz⟩))).2
      rw [boundRoot f o sz] at good
      simpa only [atom,dite_eq_left sz,decide_eq_true sgn,Named.gadget,if_true] using good
    · split_ifs at orig
      · obtain rfl := mem_singleton.mp orig
        intro T _ _
        simp [atom,project]
      · simp at orig
  have minus (f) (hf : f∈U.powersetCard r) (a) (ha : a∈negSlots (occurrences U q w) w f) :
      Divisible ambient q r (fun t => indicator (atom (f,a)) t+indicator {f.map p} t) := by
    obtain ⟨fu,sz⟩ := mem_powersetCard.mp hf
    obtain ⟨o,ho,rfl⟩ := mem_image.mp ha
    obtain ⟨mem,through,sgn⟩ := mem_filter.mp ho
    have good := (bounded f o sz (tok f o mem (mem_powersetCard.mpr ⟨through,sz⟩))).1
    rw [boundRoot f o sz] at good
    simpa only [atom,dite_eq_left sz,decide_eq_false (not_lt.mpr sgn.le),Named.gadget,Bool.false_eq_true,if_false] using good
  let c : UnitCopies U old q r w J p := {
    ambient := ambient
    ingredients := fun x h => by obtain ⟨v,hv,rfl⟩ := mem_map.mp h; exact inl_mem_disjSum.mpr hv
    atom := atom
    actual := fun _ _ => rfl
    separate := separate
    rank := rankAll
    old_inside := olds
    fresh := fun a ha B hb => by
      obtain ⟨o,_,slot⟩ := mem_biUnion.mp ha
      obtain ⟨f,k⟩ := a
      obtain ⟨rfl,face⟩ := (mem_cell ..).mp slot
      exact fresh f o B hb (mem_powersetCard.mp face).2 old
    plus := plus
    minus := minus }
  refine ⟨c,?_,?_⟩
  · rintro ⟨f,_|o⟩ active
    · have positive : 1≤q.choose r := by rw [←card_ordinary]; exact card_pos.mpr ⟨root,hr⟩
      change ({f.map p} : Finset _).card ≤ _
      rw [card_singleton]; nlinarith
    · change (atom (f,some o)).card ≤ _
      simp only [atom,dite_eq_left (oldRank _ active).2,familyMap,card_map]
      exact Named.gadget_bound root _ hr
  · change (U.disjSum _).card ≤ _
    rw [card_disjSum,card_product,card_univ]
    apply Nat.add_le_add_left
    simpa [Position,Fintype.card_finset] using Nat.mul_le_mul_right (Fintype.card (Position q)) (unit_count U q r w)

/-- The private-label constructor with the root ordering chosen from the
parameters, independently of every physical input. -/
theorem named_units_of_le (q r : ℕ) (le : r≤q) (U old : Finset V) (w : Weights V)
    (J : Finset (Finset V)) (rank : J⊆U.powersetCard r) :
    ∃ c : UnitCopies U old q r w J (Function.Embedding.inl : V ↪ UnitVertex V q),
      (∀ a∈genuine J ∪ (occurrences U q w).biUnion (cell r), (c.atom a).card ≤ (q.choose r)^2) ∧
        c.ambient.card ≤ U.card + mass U q w*q.choose r*(q*(2^q+1)) := by
  obtain ⟨root,_,sz⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin q))) (by simpa using le)
  exact named_units U old q r w J root rank (mem_ordinary.mpr sz)

end DesignThresholds.Template.Copies
