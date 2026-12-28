module

public import DesignThresholds.CopyRecipes

@[expose] public section

/-! Survivor-preserving reconstruction of the physical top-rank copy families. -/
noncomputable section
namespace DesignThresholds.Template.TopPlacement
open Replacement Signed

def assembledCopies {n N : ℕ} (X : Finset (Site n)) (a : Site n→CopyRecipe n N) (σ : Site n→Fin N→Fin n)
    (S : Site n) := if S∈X then {S} else packing (a S).pattern (σ S)

def assembledRows {n : ℕ} (X : Finset (Site n)) (signed : Site n→Weights (Fin n)) (S : Site n) :=
  if S∈X then unitRow S else signed S

/-- The signed rows, exact physical copies, old label set, injection and
placement-time variable counts of one current copy stage. -/
structure CopyState {n : ℕ} (q h w oldCap N : ℕ) (X Y forbidden : Finset (Site n)) (good : Site n→Prop)
    (P : Site n→Weights (Fin n)) (B : ℕ→ℝ) (ε : ℝ) where
  recipes : Site n→CopyRecipe n N
  assign : Site n→Fin N→Fin n
  weights : Site n→Weights (Fin n)
  fresh : Site n→Site n
  signed : Site n→Weights (Fin n)
  valid : ∀ S∈Y, (recipes S).Valid q h w oldCap S P
  placed : Stage (h:=h) (w:=w) X Y forbidden (fun S => (recipes S).old) P
    (fun S => (recipes S).pattern) good B ε assign weights fresh
  system : CopySystem q h w X Y forbidden good P (assembledCopies X recipes assign) (assembledRows X signed) B ε

def CopyState.copy {n q h w oldCap N : ℕ} {X Y forbidden : Finset (Site n)} {good : Site n→Prop}
    {P : Site n→Weights (Fin n)} {B : ℕ→ℝ} {ε : ℝ} (s : CopyState q h w oldCap N X Y forbidden good P B ε) :=
  assembledCopies X s.recipes s.assign

private theorem assemble {n q h w N oldCap M : ℕ} {X Y forbidden : Finset (Site n)} {good : Site n→Prop}
    {P : Site n→Weights (Fin n)} {B : ℕ→ℝ} {ε K : ℝ} (a : Site n→CopyRecipe n N) (σ : Site n→Fin N→Fin n)
    (v : Site n→Weights (Fin n)) (W : Site n→Site n) (signed : Site n→Weights (Fin n)) (one : 1≤w)
    (rankX : X⊆ordinary n (h+1)) (apart : Disjoint X Y) (avoids : Disjoint X forbidden)
    (valid : ∀ S∈Y, (a S).Valid q h w oldCap S P)
    (state : Stage (h:=h) (w:=w) X Y forbidden (fun S => (a S).old) P (fun S => (a S).pattern) good B ε σ v W)
    (proj : ∀ S∈Y, ∀ I : Site n, I.card<h+1 → project Finset.univ (h+1) (signed S) I=subfaceSum P S I.card I)
    (congr : ∀ S∈Y, Divisible Finset.univ q (h+1) (fun I => Copies.indicator (packing (a S).pattern (σ S)) I-signed S I))
    (lowerFresh : Site n→Site n) (prior : PhysicalHierarchy n h M K good P lowerFresh)
    (fixedGood : ∀ S∈X, ∀ C⊆S, C.card≤h → good C)
    (sparse : ∀ C : Site n, C.card≤h → (degree (X∪Y.biUnion (fun S => packing (a S).pattern (σ S))) C:ℝ) ≤
      B C.card*ε*(n:ℝ)^(h+1-C.card)) :
    CopySystem q h w X Y forbidden good P (assembledCopies X a σ) (assembledRows X signed) B ε := by
  classical
  let J := assembledCopies X a σ
  let row := assembledRows X signed
  have atX (S) (hs:S∈X) : J S={S} := ite_eq_left hs
  have atY (S) (hs:S∈Y) : J S=packing (a S).pattern (σ S) := ite_eq_right (fun hx => Finset.disjoint_left.mp apart hx hs)
  have rowX (S) (hs:S∈X) : row S=unitRow S := ite_eq_left hs
  have rowY (S) (hs:S∈Y) : row S=signed S := ite_eq_right (fun hx => Finset.disjoint_left.mp apart hx hs)
  change CopySystem q h w X Y forbidden good P J row B ε
  refine ⟨atX,rowX,?_,?_,?_,?_,?_,?_⟩
  · intro S hs T ht ne
    rcases Finset.mem_union.mp hs with sx|sy <;> rcases Finset.mem_union.mp ht with tx|ty
    · simp [atX S sx,atX T tx,ne]
    · rw [atX S sx,atY T ty,Finset.disjoint_singleton_left]
      exact fun mem => ((state.records T ty).faces S mem).2.1 sx
    · rw [atY S sy,atX T tx,Finset.disjoint_singleton_right]
      exact fun mem => ((state.records S sy).faces T mem).2.1 tx
    · rw [atY S sy,atY T ty]
      exact state.distinct S sy T ty ne
  · intro S hs I hi
    rcases Finset.mem_union.mp hs with sx|sy
    · rw [atX S sx,Finset.mem_singleton] at hi
      subst I
      exact ⟨mem_ordinary.mp (rankX sx),Finset.disjoint_left.mp avoids sx,fixedGood S sx⟩
    · rw [atY S sy] at hi
      have face := (state.records S sy).faces I hi
      exact ⟨face.1,face.2.2.1,face.2.2.2.2⟩
  · intro S hs
    rcases Finset.mem_union.mp hs with sx|sy
    · simpa only [atX S sx,Finset.card_singleton] using one
    · rw [atY S sy]
      exact Finset.card_image_le.trans (valid S sy).width
  · intro S hs I small
    rcases Finset.mem_union.mp hs with sx|sy
    · rw [rowX S sx]
      exact unit_projections S (mem_ordinary.mp (rankX sx)) P (fun T st => by
        have ts := Finset.card_lt_card st
        rw [mem_ordinary.mp (rankX sx)] at ts
        exact prior.identity T (by omega) (fixedGood S sx T st.subset (by omega))) I small
    · rw [rowY S sy]
      exact proj S sy I small
  · intro S hs
    rcases Finset.mem_union.mp hs with sx|sy
    · rw [rowX S sx,atX S sx]
      intro I _ _
      simp [project,Copies.indicator,unitRow]
    · rw [rowY S sy,atY S sy]
      exact congr S sy
  · have eq : (X∪Y).biUnion J=X∪Y.biUnion (fun S => packing (a S).pattern (σ S)) := by
      rw [Finset.union_biUnion]
      congr 1
      · ext I
        exact ⟨fun m => by obtain ⟨S,sx,mem⟩ := Finset.mem_biUnion.mp m
                           simp only [atX S sx,Finset.mem_singleton] at mem
                           exact mem ▸ sx,
          fun m => Finset.mem_biUnion.mpr ⟨I,m,by simp [atX I m]⟩⟩
      · exact Finset.biUnion_congr rfl atY
    rw [eq]
    exact sparse

/-- Repair the actual signed copies after a batch. The retained sites use
precisely their previous copies and signed coefficients, even if new sites
use a different raw integer filling. The forbidden family may include all
additional faces of surviving absorbers. -/
theorem repair_copy_state {n q h w N oldCap n₀ M : ℕ} {X₀ Y₀ forbidden₀ X Y forbidden : Finset (Site n)}
    {P₀ P : Site n→Weights (Fin n)} {good₀ good : Site n→Prop} [DecidablePred good] {B : ℕ→ℝ}
    {K R A F δ ε δ₀ ε₀ : ℝ}
    (before : CopyState q h w oldCap N X₀ Y₀ forbidden₀ good₀ P₀ B ε) (one : 1≤w)
    (rankX : X⊆ordinary n (h+1)) (rankY : Y⊆ordinary n (h+1)) (apart : Disjoint X Y)
    (priorApart : Disjoint X₀ Y₀) (avoidX : Disjoint X forbidden)
    (seed : Finset (Site n)) (was : seed⊆Y₀) (kept : seed⊆Y)
    (parents : ∀ S∈seed, ∀ T⊂S, P₀ T=P T)
    (survive : ∀ S∈seed, ∀ R∈before.copy S, R∉X ∧ R∉forbidden ∧ ∀ C⊆R, C.card≤h → good C)
    (vacant : ∀ S∈Y \ seed, ∃ a : CopyRecipe n N, a.Valid q h w oldCap S P)
    (lowerFresh : Site n→Site n) (prior : PhysicalHierarchy n h M K good P lowerFresh)
    (fixedGood : ∀ S∈X, ∀ C⊆S, C.card≤h → good C)
    (hK : 0≤K) (hR : 0≤R) (hA : 0≤A) (hF : 0≤F)
    (cal : PlacementCalibration (h+1) (w*2^(h+1)) (oldCap+N) w (A+K*R*w) F B δ₀ ε₀ n₀)
    (hn : n₀≤n) (hε : 0<ε) (hδ : δ≤δ₀) (small : ε≤ε₀) (scale : 1≤ε*n)
    (missing : ∀ C : Site n, C.card<h → good C →
      ((Finset.univ.filter (fun x => x∉C ∧ ¬good (insert x C))).card:ℝ)≤δ*n)
    (avoid : ∀ C : Site n, C.card=h → good C → (degree forbidden C:ℝ)≤(δ+F*ε)*n)
    (ridgeX : ∀ C : Site n, C.card=h → (degree X C:ℝ)≤A*ε*n)
    (ridgeY : ∀ C : Site n, C.card=h → (degree Y C:ℝ)≤R*ε*n) :
    ∃ after : CopyState q h w oldCap N X Y forbidden good P B ε, ∀ S∈seed,
      after.recipes S=before.recipes S ∧ after.assign S=before.assign S ∧ after.fresh S=before.fresh S ∧
        after.weights S=before.weights S ∧ after.copy S=before.copy S ∧ after.signed S=before.signed S := by
  classical
  let a := fun S => if m:S∈Y \ seed then (vacant S m).choose else before.recipes S
  have retain (S) (hs:S∈seed) : a S=before.recipes S := dite_eq_right (fun h => (Finset.mem_sdiff.mp h).2 hs)
  have valid (S) (hs:S∈Y) : (a S).Valid q h w oldCap S P := by
    by_cases m:S∈seed
    · rw [retain S m]
      exact (before.valid S (was m)).stable (mem_ordinary.mp (rankY hs)) (parents S m)
    · have openSite := Finset.mem_sdiff.mpr ⟨hs,m⟩
      simpa only [a,dite_eq_left openSite] using (vacant S openSite).choose_spec
  have saved (S) (hs:S∈seed) : before.copy S=packing (before.recipes S).pattern (before.assign S) :=
    ite_eq_right (fun x => Finset.disjoint_left.mp priorApart x (was hs))
  have pared := before.placed.retain seed was X forbidden P good (fun S hs T ht => by
      obtain ⟨inc,sz⟩ := Finset.mem_powersetCard.mp ht
      have sr := mem_ordinary.mp (rankY (kept hs))
      exact (parents S hs T (Finset.ssubset_iff_subset_ne.mpr ⟨inc,fun eq => by rw [eq,sr] at sz; omega⟩)).symm)
    (fun S hs R mem => survive S hs R ((saved S hs).symm ▸ mem))
  have base : Stage (h:=h) (w:=w) X seed forbidden (fun S => (a S).old) P (fun S => (a S).pattern) good B ε
      before.assign before.weights before.fresh :=
    ⟨fun S hs => by rw [retain S hs]; exact pared.records S hs,
     fun S hs T ht => by rw [retain S hs,retain T ht]; exact pared.distinct S hs T ht,pared.budget⟩
  let O := fun S => (a S).old
  let pat := fun S => (a S).pattern
  obtain ⟨σ,v,W,stage,same,sparse⟩ := refill_top X Y seed forbidden kept rankX O P pat good
    (fun S hs => (valid S (Finset.mem_sdiff.mp hs).1).data)
    (fun _ _ T ht I _ nz => (prior.valid T (Finset.mem_powersetCard.mp ht).2.le I nz).2)
    (fun S hs => by rw [Fintype.card_fin]; exact Nat.add_le_add_right (valid S (Finset.mem_sdiff.mp hs).1).labels _)
    (fun S hs => (valid S hs).width) hK hR hA hF cal hn hε hδ small scale missing avoid ridgeX
    (fun T ht => ridgeY T (mem_ordinary.mp ht)) (prior.degrees h (le_refl _)) before.assign before.weights before.fresh base
  have physical (S) (hs:S∈Y) := (valid S hs).evaluate (σ S) (stage.records S hs).injective (stage.records S hs).off
  let signed := fun S => if S∈seed then before.signed S else if hs:S∈Y then (physical S hs).choose else 0
  have physicalRow (S) (hs:S∈Y) :
      (∀ I : Site n, I.card<h+1 → project Finset.univ (h+1) (signed S) I=subfaceSum P S I.card I) ∧
      Divisible Finset.univ q (h+1) (fun I => Copies.indicator (packing (a S).pattern (σ S)) I-signed S I) := by
    by_cases m:S∈seed
    · have notX : S∉X₀ := fun hx => Finset.disjoint_left.mp priorApart hx (was m)
      have oldRow : assembledRows X₀ before.signed S=before.signed S := ite_eq_right notX
      have inOld := Finset.mem_union_right X₀ (was m)
      have proj := before.system.projected S inOld
      have congr := before.system.congruent S inOld
      rw [oldRow] at proj congr
      have cp := saved S m
      change assembledCopies X₀ before.recipes before.assign S=_ at cp
      rw [cp] at congr
      rw [show signed S=before.signed S from ite_eq_left m,retain S m,(same S m).1]
      exact ⟨fun I sm => (proj I sm).trans (congrFun (subfaceSum_unchanged (parents S m) ((mem_ordinary.mp (rankY hs)) ▸ sm)) I),congr⟩
    · simpa only [signed,ite_eq_right m,dite_eq_left hs] using (physical S hs).choose_spec
  have assembled := assemble a σ v W signed one rankX apart avoidX valid stage (fun S hs => (physicalRow S hs).1)
    (fun S hs => (physicalRow S hs).2) lowerFresh prior fixedGood sparse
  refine ⟨⟨a,σ,v,W,signed,valid,stage,assembled⟩,?_⟩
  intro S hs
  obtain ⟨sa,sv,sw⟩ := same S hs
  refine ⟨retain S hs,sa,sw,sv,?_,ite_eq_left hs⟩
  change assembledCopies X a σ S=before.copy S
  rw [assembledCopies,ite_eq_right (fun hx => Finset.disjoint_left.mp apart hx (kept hs)),saved S hs,retain S hs,sa]


/-- Calibration shared by initialization and every subsequent copy repair.
The additional surviving-absorber coefficient is chosen after B and δ₀. -/
theorem copy_repair_calibration (q h M : ℕ) (rq : h+1≤q) (K R A : ℝ) (hK : 0≤K) (hR : 0≤R) (hA : 0≤A) :
    ∃ w oldCap N n₀ : ℕ, 1≤w ∧ ∃ B : ℕ→ℝ, (∀ j, 0<B j) ∧ ∃ δ₀ : ℝ, 0<δ₀ ∧
      (∀ n≥n₀, ∀ (good : Site n→Prop) (P : Site n→Weights (Fin n)) (W : Site n→Site n),
        PhysicalHierarchy n h M K good P W → ∀ S : Site n, S.card=h+1 →
        ∃ a : CopyRecipe n N, a.Valid q h w oldCap S P) ∧
      ∀ F : ℝ, 0≤F → ∃ ε₀>0, PlacementCalibration (h+1) (w*2^(h+1)) (oldCap+N) w (A+K*R*w) F B δ₀ ε₀ n₀ := by
  obtain ⟨w,oldCap,N,nR,one,recipes⟩ := uniform_copy_recipes q h M rq
  obtain ⟨B,δ₀,dp,εbase,_,nC,cal⟩ := choose_placement_constants (h+1) (w*2^(h+1)) (oldCap+N) w
    (A+K*R*w) 0 (by positivity) (le_refl _)
  refine ⟨w,oldCap,N,max nR nC,one,B,cal.positive,δ₀,dp,fun n hn good P W => recipes n ((le_max_left ..).trans hn) good K P W,?_⟩
  intro F hF
  obtain ⟨ε₀,ep,c⟩ := cal.extra_forbidden F hF
  exact ⟨ε₀,ep,{c with large := fun n hn => c.large n ((le_max_right ..).trans hn)}⟩

/-- The empty initial stage is a valid starting state for `repair_copy_state`. -/
theorem empty_copy_state {n q h w oldCap N : ℕ} (hn : 0<n) {B : ℕ→ℝ} (hB : ∀ j, 0≤B j) {ε : ℝ} (hε : 0≤ε)
    (P : Site n→Weights (Fin n)) (good : Site n→Prop) : Nonempty (CopyState q h w oldCap N ∅ ∅ ∅ good P B ε) := by
  classical
  let a : Site n→CopyRecipe n N := fun _ => ⟨∅,∅⟩
  let σ : Site n→Fin N→Fin n := fun _ _ => ⟨0,hn⟩
  refine ⟨⟨a,σ,(fun _ _ => 0),(fun _ => ∅),(fun _ _ => 0),by simp,⟨by simp,by simp,?_⟩,
    ⟨by simp,by simp,by simp,by simp,by simp,by simp,by simp,?_⟩⟩⟩
  · intro T _
    simp only [variableDegree,Finset.sum_empty,Nat.cast_zero]
    have pos := hB T.card
    positivity
  · intro T _
    simp only [Finset.union_empty,Finset.biUnion_empty,degree,Finset.filter_empty,Finset.card_empty,Nat.cast_zero]
    have pos := hB T.card
    positivity

/-- The actual forbidden union for copy reconstruction. The second term may
be the live additional faces of all retained absorber records. -/
theorem forbidden_union_bound {n h : ℕ} (blocked retained : Finset (Site n)) (good : Site n→Prop) (δ A ε : ℝ)
    (base : ∀ S : Site n, S.card=h → good S → (degree blocked S:ℝ)≤δ*n)
    (extras : ∀ S : Site n, S.card=h → (degree retained S:ℝ)≤A*ε*n) :
    ∀ S : Site n, S.card=h → good S → (degree (blocked∪retained) S:ℝ)≤(δ+A*ε)*n := by
  intro S sz gd
  have split : degree (blocked∪retained) S≤degree blocked S+degree retained S := by
    simpa only [degree,Finset.filter_union] using Finset.card_union_le (blocked.filter (S⊆·)) (retained.filter (S⊆·))
  have nat := Nat.cast_le (α:=ℝ).mpr split
  rw [Nat.cast_add] at nat
  exact (nat.trans (add_le_add (base S sz gd) (extras S sz))).trans_eq (by ring)

/-- Drop an extra placement-time prohibition from the exported copy system
when the additional faces are subsequently handled by their own records. -/
theorem CopySystem.restrict_forbidden {n q h w : ℕ} {X Y blocked retained : Finset (Site n)} {good : Site n→Prop}
    {P row : Site n→Weights (Fin n)} {J : Site n→Finset (Site n)} {B : ℕ→ℝ} {ε : ℝ}
    (s : CopySystem q h w X Y (blocked∪retained) good P J row B ε) :
    CopySystem q h w X Y blocked good P J row B ε :=
  {s with allowed := fun S hs R hr =>
    ⟨(s.allowed S hs R hr).1,fun hb => (s.allowed S hs R hr).2.1 (Finset.mem_union_left _ hb),(s.allowed S hs R hr).2.2⟩}

end DesignThresholds.Template.TopPlacement
