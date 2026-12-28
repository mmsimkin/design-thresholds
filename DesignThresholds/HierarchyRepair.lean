module

public import DesignThresholds.PhysicalHierarchy

@[expose] public section

/-! Fixed rank-by-rank calibrations and physical rows for every ordinary
lower-hierarchy repair, independently of the number of earlier repairs. -/
noncomputable section
namespace DesignThresholds.Template.Signed
open Replacement
open scoped Classical

abbrev LowerFace (n : ℕ) := Finset (Fin n)
abbrev LowerRows (n : ℕ) := LowerFace n→Weights (Fin n)
abbrev LowerLabels (n : ℕ) := LowerFace n→LowerFace n

def fixedAt {n : ℕ} (k : ℕ) (good : LowerFace n→Prop) := (ordinary n (k+1)).filter good
def generatedAt {n : ℕ} (k : ℕ) (good : LowerFace n→Prop) := (ordinary n (k+1)).filter (fun S => ¬good S)

private theorem apart {n k : ℕ} (good : LowerFace n→Prop) : Disjoint (fixedAt k good) (generatedAt k good) :=
  Finset.disjoint_left.mpr fun _ a b => (Finset.mem_filter.mp b).2 (Finset.mem_filter.mp a).2

/-- The half-budget is saved in addition to the total physical degree. An
identity record has a canonical empty set of private labels. -/
structure SavedRank {n : ℕ} (k L : ℕ) (cap : ℕ→ℝ) (good : LowerFace n→Prop) (lower current : LowerRows n) (fresh : LowerLabels n) : Prop where
  rank : PhysicalRank n k L cap lower (fixedAt k good) (generatedAt k good) good current fresh
  units : ∀ S∈fixedAt k good, fresh S=∅
  budget : ∀ C : LowerFace n, C.card≤k+1 →
    (variableDegree Finset.univ (k+1) (generatedAt k good) current fresh C:ℝ)≤cap C.card*(n:ℝ)^(k+1-C.card)/2+L

abbrev LowerSnapshot := ∀ {n : ℕ}, (LowerFace n→Prop)→LowerRows n→LowerLabels n→Prop

def attachedRank (before : LowerSnapshot) (k L : ℕ) (cap : ℕ→ℝ) : LowerSnapshot :=
  fun good P W => ∃ a z f w, before good a f ∧ SavedRank k L cap good a z w ∧
    P=setLevel (k+1) z a ∧ W=setLevel (k+1) w f

/-- A single fixed lower hierarchy and its infinite-horizon repair operation.
The retained abstract sites are downward closed. Each of their old physical
support faces must still have all its subsets good. -/
structure HierarchyService (h M : ℕ) (K δ₀ : ℝ) (n₀ : ℕ) where
  saved : LowerSnapshot
  physical : ∀ {n : ℕ} {good : LowerFace n→Prop} {P : LowerRows n} {W : LowerLabels n}, saved good P W → PhysicalHierarchy n h M K good P W
  start : ∀ n≥n₀, ∀ (good : LowerFace n→Prop), good ∅ → (∀ S, good S → ∀ C⊆S, good C) →
    ∀ δ : ℝ, δ≤δ₀ → (∀ C : LowerFace n, C.card<h → good C → ((Finset.univ.filter (fun x => x∉C ∧ ¬good (insert x C))).card:ℝ)≤δ*n) →
    ∃ (P : LowerRows n) (W : LowerLabels n), saved good P W
  repair : ∀ n≥n₀, ∀ (old good : LowerFace n→Prop) (before : LowerRows n) (was : LowerLabels n), saved old before was →
    (∀ S, good S → old S) → good ∅ → (∀ S, good S → ∀ C⊆S, good C) →
    ∀ δ : ℝ, δ≤δ₀ → (∀ C : LowerFace n, C.card<h → good C → ((Finset.univ.filter (fun x => x∉C ∧ ¬good (insert x C))).card:ℝ)≤δ*n) →
    ∀ keep : LowerFace n→Prop, (∀ S, keep S → ∀ T⊆S, keep T) →
    (∀ S, S.card≤h → keep S → ∀ I, before S I≠0 → ∀ C⊆I, good C) →
    ∃ (P : LowerRows n) (W : LowerLabels n), saved good P W ∧ ∀ S, S.card≤h → keep S → P S=before S ∧ W S=was S

private def baseService : HierarchyService 0 1 1 1 0 where
  saved := fun good P W => good ∅ ∧ P=unitRow ∧ W=fun _ => ∅
  physical := by
    rintro n good P W ⟨base,rfl,rfl⟩
    exact empty_hierarchy n good base
  start := by
    intro n _ good empty _ _ _ _
    exact ⟨unitRow,(fun _ => ∅),empty,rfl,rfl⟩
  repair := by
    rintro n _ old good before was ⟨_,rfl,rfl⟩ _ empty _ _ _ _ keep _ _
    exact ⟨unitRow,(fun _ => ∅),⟨empty,rfl,rfl⟩,fun _ _ _ => ⟨rfl,rfl⟩⟩

/-- Uniform complete hierarchy, including the saved placement at each rank.
Both operations use the same fixed degree ceilings and the same tolerance. -/
theorem hierarchy_service (h : ℕ) :
    ∃ M : ℕ, 1≤M ∧ ∃ K : ℝ, 0<K ∧ ∃ δ₀ : ℝ, 0<δ₀ ∧ ∃ n₀ : ℕ, Nonempty (HierarchyService h M K δ₀ n₀) := by
  classical
  induction h with
  | zero => exact ⟨1,le_refl _,1,zero_lt_one,1,zero_lt_one,0,⟨baseService⟩⟩
  | succ k ih =>
    obtain ⟨M,mpos,K,kpos,δPrev,δp,nPrev,⟨service⟩⟩ := ih
    obtain ⟨L,_,cap,hcap,δNew,δn,nNew,fill⟩ := uniform_refill_level k M K kpos.le
    have level (n : ℕ) (hn:nNew≤n) (good : LowerFace n→Prop) (down : ∀ S, good S → ∀ C⊆S, good C)
        (δ : ℝ) (small : δ≤δNew) (extend : ∀ C : LowerFace n, C.card<k+1 → good C →
          ((Finset.univ.filter (fun x => x∉C ∧ ¬good (insert x C))).card:ℝ)≤δ*n)
        (P : LowerRows n) (W : LowerLabels n) (saved : service.saved good P W) (seed : Finset (LowerFace n))
        (sub : seed⊆generatedAt k good) (before : LowerRows n) (was : LowerLabels n)
        (records : ∀ S∈seed, LevelRecord Finset.univ (boundaryGround Finset.univ k S P) S P k L good (before S) (was S))
        (fixed : ∀ S∈fixedAt k good, before S=unitRow S)
        (budget : ∀ C : LowerFace n, C.card≤k+1 → (variableDegree Finset.univ (k+1) seed before was C:ℝ)≤
          cap C.card*(n:ℝ)^(k+1-C.card)/2+L) :
        ∃ v F, SavedRank k L cap good P v F ∧ ∀ S∈seed, v S=before S ∧ F S=was S := by
      have prev := service.physical saved
      obtain ⟨v,F,rank,stable,units,capV⟩ := fill n hn (fixedAt k good) (generatedAt k good) (Finset.filter_subset ..)
        (Finset.filter_subset ..) (apart good) good δ small extend P
        (fun T ht => by have eq := mem_ordinary.mp ht; simpa only [eq] using prev.mass_le T eq.le)
        (fun T ht I lt => by have eq := mem_ordinary.mp ht; simpa only [eq] using prev.projection T eq.le I (lt.trans_eq eq.symm))
        (fun T ht I _ nz => (prev.valid T (mem_ordinary.mp ht).le I nz).2)
        (fun S hs => down S (Finset.mem_filter.mp hs).2) (fun S hs T ss => by
          have sr := mem_ordinary.mp (Finset.mem_filter.mp hs).1
          have lt := Finset.card_lt_card ss
          exact prev.identity T (by omega) (down S (Finset.mem_filter.mp hs).2 T ss.subset))
        (prev.degrees k (le_refl _)) seed sub before was records fixed budget
      exact ⟨v,F,⟨rank,units,capV⟩,stable⟩
    refine ⟨max M L,mpos.trans (le_max_left ..),max K (∑ j∈Finset.range (k+2), cap j),kpos.trans_le (le_max_left ..),
      min δPrev δNew,lt_min δp δn,max nPrev nNew,⟨⟨attachedRank service.saved k L cap,?_,?_,?_⟩⟩⟩
    · rintro n good _ _ ⟨a,z,f,w,saved,rank,rfl,rfl⟩
      exact extend_hierarchy a f (service.physical saved) cap (fun j => (hcap j).le) z w rank.rank
    · intro n hn good empty down δ small extend
      obtain ⟨a,f,prev⟩ := service.start n ((le_max_left ..).trans hn) good empty down δ
        (small.trans (min_le_left ..)) (fun C sz => extend C (by omega))
      obtain ⟨v,F,rank,_⟩ := level n ((le_max_right ..).trans hn) good down δ (small.trans (min_le_right ..)) extend a f prev
        ∅ (Finset.empty_subset _) unitRow (fun _ => ∅) (by simp) (fun _ _ => rfl) (by
          intro C _
          simp only [variableDegree,Finset.sum_empty,Nat.cast_zero]
          have pos := (hcap C.card).le
          positivity)
      exact ⟨_,_,a,v,f,F,prev,rank,rfl,rfl⟩
    · rintro n hn old good _ _ ⟨a,z,f,w,loaded,prevRank,rfl,rfl⟩ loses empty down δ small extend keep closed valid
      obtain ⟨a',f',newLower,unchanged⟩ := service.repair n ((le_max_left ..).trans hn) old good a f loaded loses empty down δ
        (small.trans (min_le_left ..)) (fun C sz => extend C (by omega)) keep closed (fun S sz hs I nz C sub => by
          apply valid S (by omega) hs I _ C sub
          simpa only [setLevel,ite_eq_right (by omega : S.card≠k+1)] using nz)
      let seed := (generatedAt k good).filter keep
      have below (S : LowerFace n) (ss:S.card=k+1) (ks:keep S) (T : LowerFace n) (st:T⊂S) : a' T=a T ∧ f' T=f T := by
        have lt := Finset.card_lt_card st
        exact unchanged T (by omega) (closed S ks T st.subset)
      have seedWas (S : LowerFace n) (hs:S∈seed) : S∈generatedAt k old := by
        obtain ⟨live,ks⟩ := Finset.mem_filter.mp hs
        obtain ⟨rr,notGood⟩ := Finset.mem_filter.mp live
        have sz := mem_ordinary.mp rr
        refine Finset.mem_filter.mpr ⟨rr,fun wasGood => notGood ?_⟩
        have unit := prevRank.rank.identity S (Finset.mem_filter.mpr ⟨rr,wasGood⟩)
        exact valid S sz.le ks S (by simp [setLevel,sz,unit,unitRow]) S (Finset.Subset.refl _)
      have records (S) (hs:S∈seed) : LevelRecord Finset.univ (boundaryGround Finset.univ k S a') S a' k L good (z S) (w S) := by
        have ss := mem_ordinary.mp (Finset.mem_filter.mp (seedWas S hs)).1
        have ks := (Finset.mem_filter.mp hs).2
        exact (prevRank.rank.generated S (seedWas S hs)).rebase Finset.univ S ss a a' old (z S) (w S)
          (fun T sub => (below S ss ks T sub).1) good (fun I nz => valid S ss.le ks I (by simpa only [setLevel,ite_eq_left ss] using nz))
      have fixed (S) (hs:S∈fixedAt k good) : S∈fixedAt k old :=
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1,loses S (Finset.mem_filter.mp hs).2⟩
      obtain ⟨v,F,rank,stable⟩ := level n ((le_max_right ..).trans hn) good down δ (small.trans (min_le_right ..)) extend
        a' f' newLower seed (Finset.filter_subset ..) z w records (fun S hs => prevRank.rank.identity S (fixed S hs)) (fun C sz =>
          (Nat.cast_le.mpr (variableDegree_mono Finset.univ (k+1) (fun _ hs => seedWas _ hs) z w C)).trans (prevRank.budget C sz))
      refine ⟨_,_,⟨a',v,f',F,newLower,rank,rfl,rfl⟩,?_⟩
      intro S ss ks
      by_cases eq : S.card=k+1
      · simp only [setLevel,ite_eq_left eq]
        by_cases gd : good S
        · have hs : S∈fixedAt k good := Finset.mem_filter.mpr ⟨mem_ordinary.mpr eq,gd⟩
          exact ⟨(rank.rank.identity S hs).trans (prevRank.rank.identity S (fixed S hs)).symm,(rank.units S hs).trans (prevRank.units S (fixed S hs)).symm⟩
        · exact stable S (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_ordinary.mpr eq,gd⟩,ks⟩)
      · simpa only [setLevel,ite_eq_right eq] using unchanged S (by omega) ks


/-- All lower dependencies of an abstract set avoid the physical deletions.
A candidate q-set or a copy site may be queried as well as a lower-rank set. -/
def lowerSpared {n : ℕ} (h : ℕ) (P : LowerRows n) (drops : Finset (LowerFace n)) (S : LowerFace n) : Prop :=
  ∀ T⊆S, T.card≤h → ∀ I, P T I≠0 → ∀ C∈drops, ¬C⊆I

def goodAfter {n : ℕ} (good : LowerFace n→Prop) (drops : Finset (LowerFace n)) (S : LowerFace n) : Prop :=
  good S ∧ ∀ C∈drops, ¬C⊆S

/-- The complete lower repair for the actual deletion tests of a batch. The
only quantitative hypothesis is the missing-extension estimate after the
batch. No new parameters or degree ceilings are chosen. -/
theorem HierarchyService.repair_drops {n h M n₀ : ℕ} {K δ₀ δ : ℝ} (s : HierarchyService h M K δ₀ n₀)
    (large : n₀≤n) (old : LowerFace n→Prop) (P : LowerRows n) (W : LowerLabels n) (was : s.saved old P W)
    (empty : old ∅) (down : ∀ S, old S → ∀ C⊆S, old C) (drops : Finset (LowerFace n))
    (nonempty : ∀ D∈drops, D.Nonempty) (hδ : δ≤δ₀)
    (extend : ∀ T : LowerFace n, T.card<h → goodAfter old drops T →
      ((Finset.univ.filter (fun x => x∉T ∧ ¬goodAfter old drops (insert x T))).card:ℝ)≤δ*n) :
    ∃ (P' : LowerRows n) (W' : LowerLabels n), s.saved (goodAfter old drops) P' W' ∧
      ∀ S, S.card≤h → lowerSpared h P drops S → P' S=P S ∧ W' S=W S := by
  have goodEmpty : goodAfter old drops ∅ := ⟨empty,fun D hd sub =>
    (nonempty D hd).ne_empty (Finset.subset_empty.mp sub)⟩
  exact s.repair n large old (goodAfter old drops) P W was (fun _ hs => hs.1) goodEmpty
    (fun S hs C sub => ⟨down S hs.1 C sub,fun D hd ds => hs.2 D hd (ds.trans sub)⟩) δ hδ extend
    (lowerSpared h P drops) (fun _ ks _ sub T ts => ks T (ts.trans sub))
    (fun S ss keep I nz C cs => ⟨((s.physical was).valid S ss I nz).2 C cs,
      fun D hd dc => keep S (Finset.Subset.refl _) ss I nz D hd (dc.trans cs)⟩)

end DesignThresholds.Template.Signed
