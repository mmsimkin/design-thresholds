module

public import DesignThresholds.ProjectionRecords

@[expose] public section

/-! Construction of the ordinary signed records in Proposition 5. Designated
identity records form a downward-closed family, including the empty record. -/
noncomputable section
namespace DesignThresholds.Template.Signed
universe u
variable {V : Type u} [DecidableEq V]

/-- Physical labels accessible to the record indexed by S, including all
private labels assigned to its predecessors. -/
def scope (privateLabels : Finset V → Finset V) (S : Finset V) :=
  S ∪ S.powerset.biUnion privateLabels

private theorem scope_mono (W : Finset V → Finset V) {T S : Finset V}
    (sub : T ⊆ S) : scope W T ⊆ scope W S := by
  apply Finset.union_subset_union sub
  intro a ha
  obtain ⟨K,hK,h⟩ := Finset.mem_biUnion.mp ha
  exact Finset.mem_biUnion.mpr ⟨K,Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hK).trans sub),h⟩

/-- Unit mass on the physical set S. -/
def unitRow (S : Finset V) : Weights V := fun I => if I = S then 1 else 0

private theorem unit_project {S U : Finset V} (inside : S ⊆ U) (I : Finset V) :
    project U S.card (unitRow S) I = if I ⊆ S then 1 else 0 := by
  classical
  simp [project,unitRow,Finset.sum_ite_eq',star,Finset.mem_powersetCard,inside]

/-- Exact conditions at one site, including the parent occurrence supplying
all labels outside its private group in each fresh term. -/
structure RecordAt (U : Finset V) (keep : Finset (Finset V)) (W : Finset V → Finset V)
    (bound : ℕ) (parents : Finset V → Weights V) (S : Finset V) (value : Weights V) : Prop where
  support : ∀ B, value B ≠ 0 → B.card = S.card ∧ B ⊆ scope W S
  weight : mass U S.card value ≤ bound
  fixed : S ∈ keep → value = unitRow S
  projection : ∀ I ⊆ U, I.card < S.card → project U S.card value I = subfaceSum parents S I.card I
  parent : S ∉ keep → ∀ B, value B ≠ 0 → (B ∩ W S).Nonempty ∧
    ∃ T ∈ S.powersetCard (S.card-1), ∃ I ∈ U.powersetCard (S.card-1),
      parents T I ≠ 0 ∧ B \ W S ⊆ I

private theorem RecordAt.update {U : Finset V} {keep : Finset (Finset V)} {W : Finset V → Finset V}
    {budget cap : ℕ} {P P' : Finset V → Weights V} {S : Finset V} {v : Weights V}
    (r : RecordAt U keep W budget P S v) (bound : budget ≤ cap)
    (same : ∀ T ⊂ S, P T = P' T) : RecordAt U keep W cap P' S v := by
  refine ⟨r.support,r.weight.trans bound,r.fixed,?_,?_⟩
  · intro I inc lt
    rw [r.projection I inc lt]
    apply Finset.sum_congr rfl
    intro T ht
    obtain ⟨sub,sz⟩ := Finset.mem_powersetCard.mp ht
    rw [same T (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => by rw [eq] at sz; omega⟩)]
  · intro out B nz
    obtain ⟨fresh,T,hT,I,hI,pr,sub⟩ := r.parent out B nz
    refine ⟨fresh,T,hT,I,hI,?_,sub⟩
    obtain ⟨inc,sz⟩ := Finset.mem_powersetCard.mp hT
    by_cases zero : S.card = 0
    · have bSize := (r.support B nz).1
      have eq : B = ∅ := Finset.card_eq_zero.mp (bSize.trans zero)
      simp [eq] at fresh
    · rw [← same T (Finset.ssubset_iff_subset_ne.mpr ⟨inc,fun eq => by rw [eq] at sz; omega⟩)]
      exact pr

private theorem identity_record {U S : Finset V} {keep : Finset (Finset V)} {W : Finset V → Finset V}
    {P : Finset V → Weights V} (hS : S ∈ keep) (inU : S ⊆ U)
    (consistent : ∀ T ⊂ S, P T = unitRow T) :
    RecordAt U keep W 1 P S (unitRow S) := by
  classical
  refine ⟨?_,?_,fun _ => rfl,?_,fun out => (out hS).elim⟩
  · intro B nz
    have eq : B = S := by_contra fun ne => nz (ite_eq_right ne)
    subst B
    exact ⟨rfl,Finset.subset_union_left⟩
  · simp [mass,unitRow,apply_ite Int.natAbs,Finset.mem_powersetCard,inU,Finset.sum_ite_eq']
  · intro I _ lt
    rw [unit_project (inU)]
    have eq : subfaceSum P S I.card I = ∑ T ∈ S.powersetCard I.card, (if T = I then 1 else 0 : ℤ) := by
      apply Finset.sum_congr rfl
      intro T hT
      obtain ⟨sub,sz⟩ := Finset.mem_powersetCard.mp hT
      rw [consistent T (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun e => by rw [← sz,e] at lt; omega⟩)]
      simp [unitRow,eq_comm]
    simp [eq,Finset.sum_ite_eq',Finset.mem_powersetCard]

/-- Construct all ordinary records on a downward-closed set of indices. This
allows the top rank to be restricted to the original and template faces.
Private labels are specified at each site and may overlap at unrelated sites.
All weights and the bound are independent of any external decomposition theorem. -/
theorem record_hierarchy_uniform (height : ℕ) :
    ∃ C : ℕ, ∀ {V : Type u} [DecidableEq V], ∀ (U : Finset V) (sites keep : Finset (Finset V)) (W : Finset V → Finset V),
      (∀ S ∈ sites, S ⊆ U) → (∀ S ∈ sites, ∀ T ⊆ S, T ∈ sites) →
      ∅ ∈ keep → (∀ S ∈ keep, ∀ T ⊆ S, T ∈ keep) →
      (∀ S ∈ sites, S ∉ keep → W S ⊆ U ∧ (W S).card = S.card+(S.card-1) ∧
        ∀ T ⊂ S, Disjoint (scope W T) (W S)) →
      ∃ P : Finset V → Weights V, ∀ S ∈ sites, S.card ≤ height → RecordAt U keep W C P S (P S) := by
  classical
  induction height with
  | zero =>
    refine ⟨1,?_⟩
    intro V _ U sites keep W inside _ empty _ _
    refine ⟨unitRow,?_⟩
    intro S hS small
    have eq : S = ∅ := Finset.card_eq_zero.mp (by omega)
    exact identity_record (eq ▸ empty) (inside S hS) fun _ _ => rfl
  | succ k ih =>
    obtain ⟨M,prior⟩ := ih
    obtain ⟨L,step⟩ := next_record_uniform.{u,u} k M
    let cap := max 1 (max M L)
    have oneCap : 1 ≤ cap := Nat.le_max_left ..
    have oldCap : M ≤ cap := (Nat.le_max_left ..).trans (Nat.le_max_right ..)
    have newCap : L ≤ cap := (Nat.le_max_right ..).trans (Nat.le_max_right ..)
    refine ⟨cap,?_⟩
    intro V _ U sites keep W inside down empty kept fresh
    obtain ⟨P,hP⟩ := prior U sites keep W inside down empty kept fresh
    have construct (S : Finset V) (hs : S ∈ sites) (sz : S.card = k+1) :
        ∃ v, RecordAt U keep W cap P S v := by
      have parent (T : Finset V) (hT : T ∈ S.powersetCard k) : RecordAt U keep W M P T (P T) :=
        hP T (down S hs T (Finset.mem_powersetCard.mp hT).1) (Finset.mem_powersetCard.mp hT).2.le
      by_cases fixed : S ∈ keep
      · have id (T : Finset V) (ht : T ⊂ S) : P T = unitRow T := by
          have lt := Finset.card_lt_card ht
          exact (hP T (down S hs T (Finset.ssubset_iff_subset_ne.mp ht).1) (by omega)).fixed
            (kept S fixed T (Finset.ssubset_iff_subset_ne.mp ht).1)
        exact ⟨unitRow S,(identity_record fixed (inside S hs) id).update oneCap (fun _ _ => rfl)⟩
      obtain ⟨wIn,wSize,wFresh⟩ := fresh S hs fixed
      have pSize (T : Finset V) (ht : T ∈ S.powersetCard k) := (Finset.mem_powersetCard.mp ht).2
      have proper (T : Finset V) (ht : T ∈ S.powersetCard k) : T ⊂ S :=
        Finset.ssubset_iff_subset_ne.mpr ⟨(Finset.mem_powersetCard.mp ht).1,fun eq => by
          have s := pSize T ht; rw [eq,sz] at s; omega⟩
      obtain ⟨v,proj,weight,support⟩ := step U (W S) S P sz wIn (by simpa [sz] using wSize)
        (fun T ht => pSize T ht ▸ (parent T ht).weight)
        (fun T ht I _ nz => Finset.disjoint_of_subset_left ((parent T ht).support I nz).2 (wFresh T (proper T ht)))
        (fun I hi lt T ht => by simpa only [pSize T ht] using (parent T ht).projection I hi (lt.trans_eq (pSize T ht).symm))
      refine ⟨v,⟨?_,sz ▸ weight.trans newCap,fun h => (fixed h).elim,?_,?_⟩⟩
      · intro B nz
        obtain ⟨rank,_,_,T,hT,I,_,prev,sub⟩ := support B nz
        refine ⟨rank.trans sz.symm,?_⟩
        intro b hb
        by_cases priv : b ∈ W S
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨S,Finset.mem_powerset_self _,priv⟩)
        · exact scope_mono W (Finset.mem_powersetCard.mp hT).1 (((parent T hT).support I prev).2
            (sub (Finset.mem_sdiff.mpr ⟨hb,priv⟩)))
      · simpa only [sz] using proj
      · intro _ B nz
        simpa only [sz,Nat.add_sub_cancel] using (support B nz).2.2
    let Q (S : Finset V) := if h : S ∈ sites ∧ S.card = k+1 then (construct S h.1 h.2).choose else P S
    refine ⟨Q,?_⟩
    intro S hs small
    have same (T : Finset V) (hT : T ⊂ S) : P T = Q T := by
      have lt := Finset.card_lt_card hT
      have off : ¬ (T ∈ sites ∧ T.card = k+1) := by omega
      simp [Q,off]
    by_cases eq : S.card = k+1
    · have proof := ((construct S hs eq).choose_spec).update (Nat.le_refl _) same
      simpa only [Q,dite_eq_left (And.intro hs eq)] using proof
    · have off : ¬ (S ∈ sites ∧ S.card = k+1) := fun h => eq h.2
      have proof := (hP S hs (by omega)).update oldCap same
      simpa only [Q,dite_eq_right off] using proof

/-- Specialization to fixed label types. -/
theorem record_hierarchy (height : ℕ) :
    ∃ C : ℕ, ∀ (U : Finset V) (sites keep : Finset (Finset V)) (W : Finset V → Finset V),
      (∀ S ∈ sites, S ⊆ U) → (∀ S ∈ sites, ∀ T ⊆ S, T ∈ sites) →
      ∅ ∈ keep → (∀ S ∈ keep, ∀ T ⊆ S, T ∈ keep) →
      (∀ S ∈ sites, S ∉ keep → W S ⊆ U ∧ (W S).card = S.card+(S.card-1) ∧
        ∀ T ⊂ S, Disjoint (scope W T) (W S)) →
      ∃ P : Finset V → Weights V, ∀ S ∈ sites, S.card ≤ height → RecordAt U keep W C P S (P S) := by
  obtain ⟨C,build⟩ := record_hierarchy_uniform.{u} height
  exact ⟨C,build⟩

/-- Locally fresh labels in a physical ambient set. Different ranks use
disjoint pools, and a record avoids its own abstract vertices. -/
theorem record_label_supply (height : ℕ) (U : Finset V)
    (large : (height+1)*(3*height+1) ≤ U.card) :
    ∃ W : Finset V → Finset V, ∀ S : Finset V, S.card ≤ height →
      W S ⊆ U ∧ (W S).card = S.card+(S.card-1) ∧ ∀ T ⊂ S, Disjoint (scope W T) (W S) := by
  classical
  let m := 3*height+1
  obtain ⟨labels⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (height+1) × Fin m) (β := ↥U)
    (by simpa [m] using large)
  let row (i : Fin (height+1)) : Fin m ↪ V :=
    ⟨fun j => (labels (i,j)).val,fun _ _ eq => congrArg Prod.snd (labels.injective (Subtype.ext eq))⟩
  let pool (i : Fin (height+1)) := Finset.univ.map (row i)
  have poolSize (i) : (pool i).card = m := by simp [pool]
  have poolIn (i) : pool i ⊆ U := by
    intro v hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hv
    exact (labels (i,j)).prop
  have separate (i j : Fin (height+1)) (ij : i ≠ j) : Disjoint (pool i) (pool j) := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨c,_,eq⟩ := Finset.mem_map.mp hw
    exact ij ((congrArg Prod.fst (labels.injective (Subtype.ext eq))).symm)
  let index (S : Finset V) (hs : S.card ≤ height) : Fin (height+1) := ⟨S.card,by omega⟩
  have existsW (S : Finset V) (hs : S.card ≤ height) : ∃ w ⊆ pool (index S hs) \ S,
      w.card = S.card+(S.card-1) := by
    have eq := Finset.card_sdiff_add_card_inter (pool (index S hs)) S
    rw [poolSize] at eq
    have low := Finset.card_le_card (Finset.inter_subset_right (s₁ := pool (index S hs)) (s₂ := S))
    exact Finset.exists_subset_card_eq (by dsimp [m] at eq; omega)
  let W (S : Finset V) := if h : S.card ≤ height then (existsW S h).choose else ∅
  have spec (S : Finset V) (hs : S.card ≤ height) : W S ⊆ pool (index S hs) \ S ∧ (W S).card = S.card+(S.card-1) := by
    simpa only [W,dite_eq_left hs] using (existsW S hs).choose_spec
  refine ⟨W,?_⟩
  intro S hs
  obtain ⟨sub,size⟩ := spec S hs
  refine ⟨sub.trans (Finset.sdiff_subset.trans (poolIn _)),size,?_⟩
  intro T lt
  have tie := Finset.ssubset_iff_subset_ne.mp lt
  apply Finset.disjoint_union_left.mpr
  refine ⟨Finset.disjoint_left.mpr (fun v hv hw => (Finset.mem_sdiff.mp (sub hw)).2 (tie.1 hv)),?_⟩
  apply (Finset.disjoint_biUnion_left ..).mpr
  intro K hK
  have cap := (Finset.card_le_card (Finset.mem_powerset.mp hK)).trans_lt (Finset.card_lt_card lt)
  have cap' := cap.le.trans hs
  apply Finset.disjoint_of_subset_left ((spec K cap').1.trans Finset.sdiff_subset)
  apply Finset.disjoint_of_subset_right (sub.trans Finset.sdiff_subset)
  exact separate _ _ (fun eq => cap.ne (congrArg Fin.val eq))

/-- Full compatible hierarchy on any sufficiently large ordinary universe. -/
theorem ordinary_records_uniform (height : ℕ) :
    ∃ C : ℕ, ∀ {V : Type u} [DecidableEq V], ∀ (U : Finset V) (sites keep : Finset (Finset V)),
      (height+1)*(3*height+1) ≤ U.card →
      (∀ S ∈ sites, S ⊆ U ∧ S.card ≤ height) → (∀ S ∈ sites, ∀ T ⊆ S, T ∈ sites) →
      ∅ ∈ keep → (∀ S ∈ keep, ∀ T ⊆ S, T ∈ keep) →
      ∃ (W : Finset V → Finset V) (P : Finset V → Weights V),
        (∀ S ∈ sites, W S ⊆ U ∧ (W S).card = S.card+(S.card-1) ∧ ∀ T ⊂ S, Disjoint (scope W T) (W S)) ∧
        ∀ S ∈ sites, RecordAt U keep W C P S (P S) := by
  obtain ⟨C,build⟩ := record_hierarchy_uniform.{u} height
  refine ⟨C,?_⟩
  intro V _ U sites keep large size down empty kept
  obtain ⟨W,supply⟩ := record_label_supply height U large
  obtain ⟨P,rec⟩ := build U sites keep W (fun S hs => (size S hs).1) down empty kept
    (fun S hs _ => supply S (size S hs).2)
  exact ⟨W,P,fun S hs => supply S (size S hs).2,fun S hs => rec S hs (size S hs).2⟩

/-- Specialization to fixed label types. -/
theorem ordinary_records (height : ℕ) :
    ∃ C : ℕ, ∀ (U : Finset V) (sites keep : Finset (Finset V)),
      (height+1)*(3*height+1) ≤ U.card →
      (∀ S ∈ sites, S ⊆ U ∧ S.card ≤ height) → (∀ S ∈ sites, ∀ T ⊆ S, T ∈ sites) →
      ∅ ∈ keep → (∀ S ∈ keep, ∀ T ⊆ S, T ∈ keep) →
      ∃ (W : Finset V → Finset V) (P : Finset V → Weights V),
        (∀ S ∈ sites, W S ⊆ U ∧ (W S).card = S.card+(S.card-1) ∧ ∀ T ⊂ S, Disjoint (scope W T) (W S)) ∧
        ∀ S ∈ sites, RecordAt U keep W C P S (P S) := by
  obtain ⟨C,build⟩ := ordinary_records_uniform.{u} height
  exact ⟨C,build⟩

end DesignThresholds.Template.Signed
