module

public import DesignThresholds.RecordPlacement
public import DesignThresholds.ParentLoads

@[expose] public section

/-! Simultaneous ordinary records at one physical rank with signed occurrence loads. -/
noncomputable section
namespace DesignThresholds.Template.Signed
open Replacement
variable {V : Type*} [DecidableEq V]

/-- Actual labelled occurrences. An index below the absolute coefficient counts
a separate occurrence even when the physical face agrees. -/
def levelOccurrences (U : Finset V) (k : ℕ) (fixed sites : Finset (Finset V))
    (v : Finset V → Weights V) : Finset (Σ _ : Finset V, ℕ) :=
  (U.powersetCard k).sigma fun B => Finset.range
    ((if B∈fixed then 1 else 0) + ∑ S∈sites, (v S B).natAbs)

theorem degree_levelOccurrences (U : Finset V) (k : ℕ) (fixed sites : Finset (Finset V))
    (v : Finset V → Weights V) (rank : fixed⊆U.powersetCard k) (C : Finset V) :
    (through Sigma.fst (levelOccurrences U k fixed sites v) C).card =
      degree fixed C + ∑ S∈sites, signedDegree U k (v S) C := by
  classical
  let cnt := fun B => (if B∈fixed then 1 else 0) + ∑ S∈sites, (v S B).natAbs
  have setEq : through Sigma.fst (levelOccurrences U k fixed sites v) C =
      (star (U.powersetCard k) C).sigma (fun B => Finset.range (cnt B)) := by
    ext u
    simp only [through,levelOccurrences,star,Finset.mem_filter,Finset.mem_sigma,cnt]
    tauto
  rw [setEq,Finset.card_sigma]
  simp only [Finset.card_range,cnt,Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := star (U.powersetCard k) C) (t := sites)]
  congr 1
  rw [← Finset.sum_filter]
  have eq : (star (U.powersetCard k) C).filter (·∈fixed) = star fixed C := by
    ext f
    simp only [star,Finset.mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨rank h.1,h.2⟩,h.1⟩⟩
  rw [eq]
  simp [star,degree]

theorem signedOldDegree_eq (U F C : Finset V) (k : ℕ) (v : Weights V) :
    signedOldDegree U F k v C = if Disjoint C F then signedDegree U k v C else 0 := by
  classical
  by_cases d : Disjoint C F
  · rw [ite_eq_left d]
    unfold signedOldDegree signedDegree star
    apply Finset.sum_congr _ (by intros; rfl)
    apply Finset.filter_congr
    intro B _
    exact ⟨fun h => h.trans Finset.sdiff_subset, fun h x hx => Finset.mem_sdiff.mpr
      ⟨h hx,fun xf => Finset.disjoint_left.mp d hx xf⟩⟩
  · rw [ite_eq_right d]
    apply Finset.sum_eq_zero
    intro B hB
    obtain ⟨x,xc,xf⟩ := Finset.not_disjoint_iff.mp d
    exact ((Finset.mem_sdiff.mp ((Finset.mem_filter.mp hB).2 xc)).2 xf).elim

def variableDegree (U : Finset V) (k : ℕ) (sites : Finset (Finset V))
    (v : Finset V→Weights V) (fresh : Finset V→Finset V) (C : Finset V) : ℕ :=
  ∑ S∈sites, if Disjoint C (fresh S) then 0 else signedDegree U k (v S) C

theorem split_signedDegree (U : Finset V) (k : ℕ) (sites : Finset (Finset V))
    (v : Finset V→Weights V) (fresh : Finset V→Finset V) (C : Finset V) :
    (∑ S∈sites, signedDegree U k (v S) C) =
      (∑ S∈sites, signedOldDegree U (fresh S) k (v S) C) + variableDegree U k sites v fresh C := by
  rw [variableDegree,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  rw [signedOldDegree_eq]
  split <;> simp_all

theorem signedDegree_le_mass (U : Finset V) (k : ℕ) (v : Weights V) (C : Finset V) :
    signedDegree U k v C ≤ mass U k v :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun _ _ _ => Nat.zero_le _)

/-- Mathematical data retained at each issued site. -/
structure LevelRecord (U O : Finset V) (S : Finset V) (P : Finset V→Weights V)
    (k L : ℕ) (good : Finset V→Prop) (v : Weights V) (W : Finset V) : Prop where
  project_eq : ∀ I⊆U, I.card<k+1 → project U (k+1) v I=subfaceSum P S I.card I
  short : mass U (k+1) v≤L
  disjoint : Disjoint O W
  inside : W⊆U
  support : ∀ B, v B≠0 → B.card=k+1 ∧ (B∩W).Nonempty ∧
    (∃ T∈S.powersetCard k, ∃ I∈U.powersetCard k, P T I≠0 ∧ B \ W ⊆ I) ∧
    ∀ C⊆B, good C

/-- At a prefix of actual records the old-parent bound and the variable
invariant imply the full placement budget. Identity faces are counted too. -/
theorem level_load {n k L : ℕ} (fixed sites : Finset (Finset (Fin n)))
    (rFixed : fixed⊆ordinary n (k+1)) (rSites : sites⊆ordinary n (k+1))
    (O fresh : Finset (Fin n)→Finset (Fin n)) (P v : Finset (Fin n)→Weights (Fin n))
    (good : Finset (Fin n)→Prop)
    (records : ∀ S∈sites, LevelRecord Finset.univ (O S) S P k L good (v S) (fresh S))
    {K : ℝ} (hK : 0≤K) (lower : ∀ C : Finset (Fin n), C.card≤k →
      (∑ T∈ordinary n k, (signedDegree Finset.univ k (P T) C:ℝ)) ≤ K*(n:ℝ)^(k-C.card))
    (B : ℕ→ℝ) (cover : ∀ j, 2*((1+K*L)+L) ≤ B j) (hn : 0<n)
    (varCap : ∀ C : Finset (Fin n), C.card≤k+1 →
      (variableDegree Finset.univ (k+1) sites v fresh C:ℝ)≤B C.card*(n:ℝ)^(k+1-C.card)/2+L)
    (C : Finset (Fin n)) (small : C.card≤k+1) :
    ((through Sigma.fst (levelOccurrences Finset.univ (k+1) fixed sites v) C).card:ℝ) ≤
      B C.card*(n:ℝ)^(k+1-C.card) := by
  classical
  have old := signed_old_charge_scaled Finset.univ sites fresh P v L (fun S hs => (records S hs).short)
    (fun S hs B' nz => ((records S hs).support B' nz).2.2.1)
    (α := 1) (η := 1) (by norm_num) (by norm_num) hK (fun T ht => by
      simpa using (Nat.cast_le (α := ℝ).mpr (ordinary_extensions sites rSites T (mem_ordinary.mp ht)))) lower C
  simp only [mul_one] at old
  have ident := Nat.cast_le (α := ℝ).mpr (identity_source fixed rFixed C small)
  rw [Nat.cast_pow] at ident
  have piece := varCap C small
  have s1 : 1 ≤ (n:ℝ)^(k+1-C.card) := one_le_pow₀ (by exact_mod_cast hn)
  have budget := mul_le_mul_of_nonneg_right (cover C.card) (le_trans zero_le_one s1)
  have cost := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) L) s1
  rw [degree_levelOccurrences _ _ _ _ _ rFixed,split_signedDegree _ _ _ v fresh,
    Nat.cast_add,Nat.cast_add]
  change ((through id fixed C).card:ℝ) + _ ≤ _
  rw [Nat.cast_sum]
  linarith only [old,ident,piece,budget,cost]

/-- Removing any collection of previous records preserves the variable budget. -/
theorem variableDegree_mono (U : Finset V) (k : ℕ) {small big : Finset (Finset V)}
    (sub : small⊆big) (v : Finset V→Weights V) (W : Finset V→Finset V) (C : Finset V) :
    variableDegree U k small v W C≤variableDegree U k big v W C :=
  Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)

theorem variable_le_total (U : Finset V) (k : ℕ) (fixed sites : Finset (Finset V))
    (v : Finset V→Weights V) (fresh : Finset V→Finset V) (C : Finset V) (rank : fixed⊆U.powersetCard k) :
    variableDegree U k sites v fresh C ≤ (through Sigma.fst (levelOccurrences U k fixed sites v) C).card := by
  rw [degree_levelOccurrences _ _ _ _ _ rank, split_signedDegree _ _ _ v fresh]
  omega

theorem variable_insert {U : Finset V} {k : ℕ} {sites : Finset (Finset V)}
    {S : Finset V} (out : S∉sites) (v : Finset V→Weights V) (fresh : Finset V→Finset V)
    (z : Weights V) (F C : Finset V) :
    variableDegree U k (insert S sites) (Function.update v S z) (Function.update fresh S F) C =
      (if Disjoint C F then 0 else signedDegree U k z C) + variableDegree U k sites v fresh C := by
  rw [variableDegree,Finset.sum_insert out,Function.update_self,Function.update_self]
  apply congrArg ((if Disjoint C F then 0 else signedDegree U k z C) + ·)
  apply Finset.sum_congr rfl
  intro T ht
  have ne : T≠S := fun eq => out (eq ▸ ht)
  simp only [Function.update_of_ne ne]

theorem variable_invariant_step {k g L : ℕ} {U S O F : Finset V}
    {fixed sites : Finset (Finset V)} (out : S∉sites) (rank : fixed⊆U.powersetCard k)
    (v : Finset V→Weights V) (W : Finset V→Finset V) (z : Weights V)
    (short : mass U k z≤L) (sep : Disjoint O F) (threshold : Finset V→ℝ)
    (previous : ∀ C, C.card≤g → (variableDegree U k sites v W C:ℝ)≤threshold C+L)
    (test : ∀ B, z B≠0 → ∀ C⊆B, C.card≤g → ¬C⊆O →
      ((through Sigma.fst (levelOccurrences U k fixed sites v) C).card:ℝ)<threshold C) :
    ∀ C : Finset V, C.card≤g → (variableDegree U k (insert S sites) (Function.update v S z)
      (Function.update W S F) C:ℝ)≤threshold C+L := by
  intro C sz
  rw [variable_insert out]
  by_cases d : Disjoint C F
  · simpa only [ite_eq_left d,zero_add] using previous C sz
  rw [ite_eq_right d,Nat.cast_add]
  by_cases empty : signedDegree U k z C=0
  · simpa [empty] using previous C sz
  obtain ⟨B,hB,nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show (∑ B∈star (U.powersetCard k) C, (z B).natAbs)≠0 from empty)
  have cap := test B (fun zero => nz (by simp [zero])) C (Finset.mem_filter.mp hB).2 sz
    (fun sub => d (Finset.disjoint_of_subset_left sub sep))
  have old := (Nat.cast_le (α := ℝ).mpr (variable_le_total U k fixed sites v W C rank)).trans cap.le
  have new := Nat.cast_le (α := ℝ).mpr ((signedDegree_le_mass U k z C).trans short)
  linarith only [old,new]

/-- Rebuild an arbitrary vacant set of nonidentity sites. Surviving records keep
their original coefficients and physical private labels in every completion.
Both the saturation invariant and the full degree bound are returned. -/
theorem refill_physical_level {n k L Q labels n₀ : ℕ} (fixed sites : Finset (Finset (Fin n)))
    (seed : Finset (Finset (Fin n))) (subset : seed⊆sites)
    (rFixed : fixed⊆ordinary n (k+1)) (rSites : sites⊆ordinary n (k+1)) (separate : Disjoint fixed sites)
    (O raw : Finset (Fin n)→Finset (Fin n)) (P pattern : Finset (Fin n)→Weights (Fin n))
    (good : Finset (Fin n)→Prop) [DecidablePred good]
    (prior : ∀ S∈sites \ seed, ∀ I : Finset (Fin n), I.card<k → ∀ T∈S.powersetCard k,
      project Finset.univ k (P T) I=subfaceSum P T I.card I)
    (olds : ∀ S∈sites \ seed, ∀ I∈ordinary n k, subfaceSum P S k I≠0 → I⊆O S)
    (oldGood : ∀ S∈sites \ seed, ∀ I∈(O S).powersetCard k, subfaceSum P S k I≠0 → ∀ C⊆I, good C)
    (dis : ∀ S∈sites \ seed, Disjoint (O S) (raw S))
    (filled : ∀ S∈sites \ seed, OldFilling (O S) (raw S) (k+1) k (subfaceSum P S k) (pattern S))
    (short : ∀ S∈sites \ seed, mass (O S∪raw S) (k+1) (pattern S)≤L)
    (labelCap : ∀ S∈sites \ seed, (O S).card+(raw S).card≤labels) (termCap : L*2^(k+1)≤Q)
    {B : ℕ→ℝ} {K δ δ₀ ε₀ : ℝ} (hK : 0≤K)
    (cal : PlacementCalibration (k+1) Q labels L (1+K*L) 0 B δ₀ ε₀ n₀)
    (hn : n₀≤n) (hδ : δ≤δ₀)
    (missing : ∀ C : Finset (Fin n), C.card<k+1 → good C →
      ((Finset.univ.filter (fun x => x∉C ∧ ¬good (insert x C))).card:ℝ)≤δ*n)
    (lower : ∀ C : Finset (Fin n), C.card≤k →
      (∑ T∈ordinary n k, (signedDegree Finset.univ k (P T) C:ℝ)) ≤ K*(n:ℝ)^(k-C.card)) 
    (before : Finset (Fin n)→Weights (Fin n)) (priorFresh : Finset (Fin n)→Finset (Fin n))
    (keptRecords : ∀ S∈seed, LevelRecord Finset.univ (O S) S P k L good (before S) (priorFresh S))
    (keptUnits : ∀ S∈fixed, before S=unitRow S)
    (keptBudget : ∀ C : Finset (Fin n), C.card≤k+1 →
       (variableDegree Finset.univ (k+1) seed before priorFresh C:ℝ)≤B C.card*(n:ℝ)^(k+1-C.card)/2+L) :
    ∃ (v : Finset (Fin n)→Weights (Fin n)) (W : Finset (Fin n)→Finset (Fin n)),
      (∀ S∈sites, LevelRecord Finset.univ (O S) S P k L good (v S) (W S)) ∧
      (∀ S∈fixed, v S=unitRow S) ∧ (∀ S∈seed, v S=before S ∧ W S=priorFresh S) ∧
      (∀ C : Finset (Fin n), C.card≤k+1 →
        (variableDegree Finset.univ (k+1) sites v W C:ℝ)≤B C.card*(n:ℝ)^(k+1-C.card)/2+L) ∧
      ∀ C : Finset (Fin n), C.card≤k+1 →
        ((degree fixed C:ℝ) + ∑ S∈sites, (signedDegree Finset.univ (k+1) (v S) C:ℝ)) ≤
          B C.card*(n:ℝ)^(k+1-C.card) := by
  classical
  let U := (Finset.univ : Finset (Fin n))
  have usize : U.card=n := by simp [U]
  have npos := (cal.large n hn).1
  let th := fun C : Finset (Fin n) => B C.card*(n:ℝ)^(k+1-C.card)/2
  let partialState := fun (H : Finset (Finset (Fin n))) (v : Finset (Fin n)→Weights (Fin n)) (W : Finset (Fin n)→Finset (Fin n)) =>
    (∀ S∈H, LevelRecord U (O S) S P k L good (v S) (W S)) ∧ (∀ S∈fixed, v S=unitRow S) ∧
      ∀ C : Finset (Fin n), C.card≤k+1 → (variableDegree U (k+1) H v W C:ℝ)≤th C+L
  let keptSame := fun (v : Finset (Fin n)→Weights (Fin n)) (W : Finset (Fin n)→Finset (Fin n)) =>
    ∀ S∈seed, v S=before S ∧ W S=priorFresh S
  have build (H : Finset (Finset (Fin n))) (allowed : H⊆sites \ seed) :
      ∃ v W, partialState (seed∪H) v W ∧ keptSame v W := by
    induction H using Finset.induction_on with
    | empty =>
      rw [Finset.union_empty]
      exact ⟨before,priorFresh,⟨keptRecords,keptUnits,keptBudget⟩,fun _ _ => ⟨rfl,rfl⟩⟩
    | @insert S tail out ih =>
      have okTail := (Finset.subset_insert S tail).trans allowed
      have missingSite := allowed (Finset.mem_insert_self S tail)
      obtain ⟨sm,noSeed⟩ := Finset.mem_sdiff.mp missingSite
      let H := seed∪tail
      have ok : H⊆sites := Finset.union_subset subset (okTail.trans Finset.sdiff_subset)
      have absent : S∉H := fun h => (Finset.mem_union.mp h).elim noSeed out
      obtain ⟨v,W,⟨records,units,varCap⟩,stable⟩ := ih okTail
      rw [Finset.union_insert]
      let kept := levelOccurrences U (k+1) fixed H v
      have load (C : Finset (Fin n)) (sz : C.card≤k+1) : ((through Sigma.fst kept C).card:ℝ)≤B C.card*(n:ℝ)^(k+1-C.card) :=
        level_load fixed H rFixed (ok.trans rSites) O W P v good records hK lower B cal.covers npos varCap C sz
      obtain ⟨z,F,proj,massEq,sep,inside,_,support⟩ := place_lower_record U (O S) (raw S) S P k (mem_ordinary.mp (rSites sm))
        (dis S missingSite) (Finset.subset_univ _) (fun I _ => prior S missingSite I) (olds S missingSite) (pattern S) (filled S missingSite)
        good Sigma.fst kept cal (by rwa [usize]) hδ (le_refl _) (labelCap S missingSite)
        ((Nat.mul_le_mul_right _ (short S missingSite)).trans termCap)
        (fun e he => (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp he).1).2)
        (fun C _ sz => by rw [usize]; exact load C sz)
        (fun C _ sz gd => by rw [usize]; exact missing C sz gd) (oldGood S missingSite)
      have newShort := massEq.le.trans (short S missingSite)
      refine ⟨Function.update v S z,Function.update W S F,⟨?_,?_,?_⟩,?_⟩
      · intro T ht
        rcases Finset.mem_insert.mp ht with eq|ht
        · subst T
          rw [Function.update_self,Function.update_self]
          refine ⟨proj,newShort,sep,inside,?_⟩
          intro b nz
          obtain ⟨sz,meets,owner,checks⟩ := support b nz
          obtain ⟨T,hT,I,hI,nonzero,sub⟩ := owner
          have hi := Finset.mem_powersetCard.mp hI
          exact ⟨sz,meets,⟨T,hT,I,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hi.2⟩,nonzero,sub⟩,
            fun C cb => (checks C cb).1⟩
        · have ne : T≠S := fun eq => absent (eq ▸ ht)
          simpa only [Function.update_of_ne ne] using records T ht
      · intro T ht
        rw [Function.update_of_ne (show T≠S from fun eq => Finset.disjoint_left.mp separate ht (eq ▸ sm))]
        exact units T ht
      · apply variable_invariant_step (F := F) absent rFixed v W z newShort sep th varCap
        intro b nz C sub _ outside
        have chk := ((support b nz).2.2.2 C sub).2 outside
        simpa only [usize] using chk
      · intro T ht
        have ne : T≠S := fun eq => noSeed (eq ▸ ht)
        simpa only [Function.update_of_ne ne] using stable T ht
  obtain ⟨v,W,all,stable⟩ := build (sites \ seed) (Finset.Subset.refl _)
  rw [Finset.union_sdiff_of_subset subset] at all
  obtain ⟨records,unit,varCap⟩ := all
  refine ⟨v,W,records,unit,stable,varCap,?_⟩
  intro C sz
  have cap := level_load fixed sites rFixed rSites O W P v good records hK lower B cal.covers npos varCap C sz
  rw [degree_levelOccurrences _ _ _ _ _ rFixed,Nat.cast_add,Nat.cast_sum] at cap
  exact cap

/-- Finite induction over the nonidentity sites of a complete ordinary
rank. Its physical signed rows coexist, with the unit records on fixed
sites already counted in all saturation tests and in the final load. -/
theorem physical_level {n k L Q labels n₀ : ℕ} (fixed sites : Finset (Finset (Fin n)))
    (rFixed : fixed⊆ordinary n (k+1)) (rSites : sites⊆ordinary n (k+1)) (separate : Disjoint fixed sites)
    (O raw : Finset (Fin n)→Finset (Fin n)) (P pattern : Finset (Fin n)→Weights (Fin n))
    (good : Finset (Fin n)→Prop) [DecidablePred good]
    (prior : ∀ S∈sites, ∀ I : Finset (Fin n), I.card<k → ∀ T∈S.powersetCard k,
      project Finset.univ k (P T) I=subfaceSum P T I.card I)
    (olds : ∀ S∈sites, ∀ I∈ordinary n k, subfaceSum P S k I≠0 → I⊆O S)
    (oldGood : ∀ S∈sites, ∀ I∈(O S).powersetCard k, subfaceSum P S k I≠0 → ∀ C⊆I, good C)
    (dis : ∀ S∈sites, Disjoint (O S) (raw S))
    (filled : ∀ S∈sites, OldFilling (O S) (raw S) (k+1) k (subfaceSum P S k) (pattern S))
    (short : ∀ S∈sites, mass (O S∪raw S) (k+1) (pattern S)≤L)
    (labelCap : ∀ S∈sites, (O S).card+(raw S).card≤labels) (termCap : L*2^(k+1)≤Q)
    {B : ℕ→ℝ} {K δ δ₀ ε₀ : ℝ} (hK : 0≤K)
    (cal : PlacementCalibration (k+1) Q labels L (1+K*L) 0 B δ₀ ε₀ n₀)
    (hn : n₀≤n) (hδ : δ≤δ₀)
    (missing : ∀ C : Finset (Fin n), C.card<k+1 → good C →
      ((Finset.univ.filter (fun x => x∉C ∧ ¬good (insert x C))).card:ℝ)≤δ*n)
    (lower : ∀ C : Finset (Fin n), C.card≤k →
      (∑ T∈ordinary n k, (signedDegree Finset.univ k (P T) C:ℝ)) ≤ K*(n:ℝ)^(k-C.card)) :
    ∃ (v : Finset (Fin n)→Weights (Fin n)) (W : Finset (Fin n)→Finset (Fin n)),
      (∀ S∈sites, LevelRecord Finset.univ (O S) S P k L good (v S) (W S)) ∧
      (∀ S∈fixed, v S=unitRow S) ∧
      ∀ C : Finset (Fin n), C.card≤k+1 →
        ((degree fixed C:ℝ) + ∑ S∈sites, (signedDegree Finset.univ (k+1) (v S) C:ℝ)) ≤
          B C.card*(n:ℝ)^(k+1-C.card) := by
  classical
  obtain ⟨v,W,records,units,_,_,load⟩ := refill_physical_level fixed sites ∅ (Finset.empty_subset _)
    rFixed rSites separate O raw P pattern good (by simpa using prior) (by simpa using olds)
    (by simpa using oldGood) (by simpa using dis) (by simpa using filled) (by simpa using short)
    (by simpa using labelCap) termCap hK cal hn hδ missing lower unitRow (fun _ => ∅) (by simp) (fun _ _ => rfl) (by
      intro C _
      simp only [variableDegree,Finset.sum_empty,Nat.cast_zero]
      exact add_nonneg (div_nonneg (mul_nonneg (cal.positive _).le (pow_nonneg (Nat.cast_nonneg _) _)) (by norm_num))
        (Nat.cast_nonneg L))
  exact ⟨v,W,records,units,load⟩

theorem unit_degree {U S : Finset V} {k : ℕ} (rank : S∈U.powersetCard k) (C : Finset V) :
    signedDegree U k (unitRow S) C = if C⊆S then 1 else 0 := by
  classical
  simp [signedDegree,unitRow,apply_ite Int.natAbs,Finset.sum_ite_eq',star,rank]

private theorem degree_assembled {n k : ℕ} {fixed sites : Finset (Finset (Fin n))}
    (rf : fixed⊆ordinary n k) (rs : sites⊆ordinary n k) (dis : Disjoint fixed sites)
    (v : Finset (Fin n)→Weights (Fin n)) (units : ∀ S∈fixed, v S=unitRow S)
    (off : ∀ S∉fixed∪sites, v S=0) (C : Finset (Fin n)) :
    (∑ S∈ordinary n k, (signedDegree Finset.univ k (v S) C:ℝ)) =
      (degree fixed C:ℝ) + ∑ S∈sites, (signedDegree Finset.univ k (v S) C:ℝ) := by
  classical
  rw [← Finset.sum_subset (Finset.union_subset rf rs) (fun S _ ho => by
    rw [off S ho]; simp [signedDegree]),Finset.sum_union dis]
  congr 1
  change (∑ S∈fixed, ((signedDegree Finset.univ k (v S) C:ℕ):ℝ)) = _
  rw [← Nat.cast_sum]
  apply congrArg Nat.cast
  calc
    _ = ∑ S∈fixed, if C⊆S then 1 else 0 := Finset.sum_congr rfl fun S hs => by rw [units S hs,unit_degree (rf hs) C]
    _ = _ := by rw [← Finset.sum_filter]; simp [degree]

theorem unit_projections {n k : ℕ} (S : Finset (Fin n)) (sz : S.card=k+1)
    (P : Finset (Fin n)→Weights (Fin n)) (units : ∀ T⊂S, P T=unitRow T)
    (I : Finset (Fin n)) (small : I.card<k+1) :
    project Finset.univ (k+1) (unitRow S) I = subfaceSum P S I.card I := by
  classical
  have left : project Finset.univ (k+1) (unitRow S) I = if I⊆S then 1 else 0 := by
    simp [project,unitRow,Finset.sum_ite_eq',star,Finset.mem_powersetCard,sz]
  rw [left]
  unfold subfaceSum
  have changeRows : (∑ T∈S.powersetCard I.card, P T I) = ∑ T∈S.powersetCard I.card, unitRow T I :=
    Finset.sum_congr rfl fun T ht => by
      obtain ⟨sub,rank⟩ := Finset.mem_powersetCard.mp ht
      rw [units T (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => by rw [eq,sz] at rank; omega⟩)]
  rw [changeRows]
  simp [unitRow,Finset.mem_powersetCard]

/-- A physical rank with actual absolute multiplicities across *all* abstract
sites, so that its degree estimate can be supplied directly at the next rank. -/
structure PhysicalRank (n k L : ℕ) (cap : ℕ→ℝ) (P : Finset (Fin n)→Weights (Fin n))
    (fixed sites : Finset (Finset (Fin n))) (good : Finset (Fin n)→Prop)
    (v : Finset (Fin n)→Weights (Fin n)) (W : Finset (Fin n)→Finset (Fin n)) : Prop where
  generated : ∀ S∈sites, LevelRecord Finset.univ (boundaryGround Finset.univ k S P) S P k L good (v S) (W S)
  identity : ∀ S∈fixed, v S=unitRow S
  inactive : ∀ S∉fixed∪sites, v S=0
  projections : ∀ S∈fixed∪sites, ∀ I : Finset (Fin n), I.card<k+1 →
    project Finset.univ (k+1) (v S) I=subfaceSum P S I.card I
  mass_le : ∀ S, mass Finset.univ (k+1) (v S)≤L
  good_support : ∀ S B, v S B≠0 → B.card=k+1 ∧ ∀ C⊆B, good C
  degrees : ∀ C : Finset (Fin n), C.card≤k+1 →
    (∑ S∈ordinary n (k+1), (signedDegree Finset.univ (k+1) (v S) C:ℝ)) ≤ cap C.card*(n:ℝ)^(k+1-C.card)

/-- Starting from the preceding compatible physical arrays, construct a
whole ordinary level. The signed mass, degree constants and small tolerance
are all fixed before n, the good complex and the input arrays. -/
theorem uniform_refill_level (k M : ℕ) (K : ℝ) (hK : 0≤K) :
    ∃ L : ℕ, 1≤L ∧ ∃ cap : ℕ→ℝ, (∀ j, 0<cap j) ∧ ∃ δ₀ : ℝ, 0<δ₀ ∧ ∃ n₀ : ℕ,
    ∀ n≥n₀, ∀ (fixed sites : Finset (Finset (Fin n))), fixed⊆ordinary n (k+1) →
    sites⊆ordinary n (k+1) → Disjoint fixed sites →
    ∀ (good : Finset (Fin n)→Prop) [DecidablePred good], ∀ δ : ℝ, δ≤δ₀ →
    (∀ C : Finset (Fin n), C.card<k+1 → good C →
      ((Finset.univ.filter (fun x => x∉C ∧ ¬good (insert x C))).card:ℝ)≤δ*n) →
    ∀ P : Finset (Fin n)→Weights (Fin n),
      (∀ T∈ordinary n k, mass Finset.univ k (P T)≤M) →
      (∀ T∈ordinary n k, ∀ I : Finset (Fin n), I.card<k →
        project Finset.univ k (P T) I=subfaceSum P T I.card I) →
      (∀ T∈ordinary n k, ∀ I∈ordinary n k, P T I≠0 → ∀ C⊆I, good C) →
      (∀ S∈fixed, ∀ C⊆S, good C) → (∀ S∈fixed, ∀ T⊂S, P T=unitRow T) →
      (∀ C : Finset (Fin n), C.card≤k →
        (∑ T∈ordinary n k, (signedDegree Finset.univ k (P T) C:ℝ)) ≤ K*(n:ℝ)^(k-C.card)) →
      ∀ seed⊆sites, ∀ (before : Finset (Fin n)→Weights (Fin n)) (priorFresh : Finset (Fin n)→Finset (Fin n)),
      (∀ S∈seed, LevelRecord Finset.univ (boundaryGround Finset.univ k S P) S P k L good (before S) (priorFresh S)) →
      (∀ S∈fixed, before S=unitRow S) →
      (∀ C : Finset (Fin n), C.card≤k+1 →
        (variableDegree Finset.univ (k+1) seed before priorFresh C:ℝ)≤cap C.card*(n:ℝ)^(k+1-C.card)/2+L) →
      ∃ v W, PhysicalRank n k L cap P fixed sites good v W ∧
        (∀ S∈seed, v S=before S ∧ W S=priorFresh S) ∧ (∀ S∈fixed, W S=∅) ∧
        ∀ C : Finset (Fin n), C.card≤k+1 →
          (variableDegree Finset.univ (k+1) sites v W C:ℝ)≤cap C.card*(n:ℝ)^(k+1-C.card)/2+L := by
  classical
  obtain ⟨rawL,prepare⟩ := record_pattern_uniform.{0,0} k M
  let L := max 1 rawL
  let labels := ((k+1)*M)*k + ((k+1)+k)
  obtain ⟨cap,δ₀,pos,ε₀,_,nCal,cal⟩ := choose_placement_constants (k+1) (L*2^(k+1)) labels L
    (1+K*L) 0 (by positivity) (le_refl _)
  refine ⟨L,le_max_left ..,cap,cal.positive,δ₀,pos,max nCal labels,?_⟩
  intro n hn fixed sites rFixed rSites separate good _ δ hδ missing P prevMass prevProj prevGood fixedGood units lower seed subset before priorFresh kept keptUnits budget
  let U := (Finset.univ : Finset (Fin n))
  let O := fun S => boundaryGround U k S P
  have prepared (S) (hs : S∈sites) := prepare U S P (mem_ordinary.mp (rSites hs))
    (fun T hT => prevMass T (mem_ordinary.mpr (Finset.mem_powersetCard.mp hT).2))
    (fun I _ hi T hT => prevProj T (mem_ordinary.mpr (Finset.mem_powersetCard.mp hT).2) I hi)
  have raw (S) (hs : S∈sites) : ∃ W : Finset (Fin n), ∃ z : Weights (Fin n),
      Disjoint (O S) W ∧ (O S).card+W.card≤labels ∧
      OldFilling (O S) W (k+1) k (subfaceSum P S k) z ∧ mass (O S∪W) (k+1) z≤L := by
    obtain ⟨inc,os,_,supply⟩ := prepared S hs
    have cardO : (O S).card≤((k+1)*M)*k := os
    have room : labels≤n := (le_max_right ..).trans hn
    have enough : (k+1)+k ≤ (U \ O S).card := by
      rw [Finset.card_sdiff_of_subset inc, show U.card=n by simp [U]]
      dsimp [labels] at room
      omega
    obtain ⟨W,sub,sz⟩ := Finset.exists_subset_card_eq enough
    have dis : Disjoint (O S) W := Finset.disjoint_left.mpr fun _ ho hw => (Finset.mem_sdiff.mp (sub hw)).2 ho
    obtain ⟨z,fill,massZ⟩ := supply W dis sz
    exact ⟨W,z,dis,by dsimp [labels]; omega,fill,massZ.trans (le_max_right ..)⟩
  choose! rawLabels pattern sep labelsOk fill short using raw
  have oldGood (S) (hs : S∈sites) (I) (hi : I∈(O S).powersetCard k) (nz : subfaceSum P S k I≠0) :
      ∀ C⊆I, good C := by
    obtain ⟨T,hT,nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
    exact prevGood T (mem_ordinary.mpr (Finset.mem_powersetCard.mp hT).2) I
      (mem_ordinary.mpr (Finset.mem_powersetCard.mp hi).2) nonzero
  have side {S} (hs:S∈sites \ seed) := (Finset.mem_sdiff.mp hs).1
  obtain ⟨v,W,records,unchanged,stable,varCap,degreeBound⟩ := refill_physical_level fixed sites seed subset rFixed rSites separate O rawLabels
    P pattern good (fun _ _ I small T ht => prevProj T (mem_ordinary.mpr (Finset.mem_powersetCard.mp ht).2) I small)
    (fun S hs => (prepared S (side hs)).2.2.1) (fun S hs => oldGood S (side hs)) (fun S hs => sep S (side hs))
    (fun S hs => fill S (side hs)) (fun S hs => short S (side hs)) (fun S hs => labelsOk S (side hs)) (le_refl _)
    hK cal ((le_max_left ..).trans hn) hδ missing lower before priorFresh kept keptUnits budget
  let z := fun S => if S∈fixed∪sites then v S else 0
  have active (S) (hs : S∈fixed∪sites) : z S=v S := ite_eq_left hs
  have keep (S) (hs : S∈fixed) : z S=unitRow S := (active S (Finset.mem_union_left _ hs)).trans (unchanged S hs)
  have omitRow (S) (hs : S∉fixed∪sites) : z S=0 := ite_eq_right hs
  let newFresh := fun S => if S∈sites then W S else ∅
  have fr (S) (hs:S∈sites) : newFresh S=W S := ite_eq_left hs
  refine ⟨z,newFresh,⟨fun S hs => ?_,keep,omitRow,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · rw [active S (Finset.mem_union_right _ hs),fr S hs]
    exact records S hs
  · intro S hs I small
    rcases Finset.mem_union.mp hs with h|h
    · rw [keep S h]
      exact unit_projections S (mem_ordinary.mp (rFixed h)) P (units S h) I small
    · rw [active S (Finset.mem_union_right _ h)]
      exact (records S h).project_eq I (Finset.subset_univ _) small
  · intro S
    by_cases valid : S∈fixed∪sites
    · rcases Finset.mem_union.mp valid with h|h
      · rw [keep S h]
        have sz := mem_ordinary.mp (rFixed h)
        simp [mass,unitRow,apply_ite Int.natAbs,Finset.sum_ite_eq',Finset.mem_powersetCard,sz,L]
      · rw [active S valid]
        exact (records S h).short
    · rw [omitRow S valid]
      simp [mass]
  · intro S T nz
    by_cases valid : S∈fixed∪sites
    · rcases Finset.mem_union.mp valid with h|h
      · have eq : T=S := by_contra fun ne => nz (by rw [keep S h]; exact ite_eq_right ne)
        subst T
        exact ⟨mem_ordinary.mp (rFixed h),fixedGood S h⟩
      · rw [active S valid] at nz
        have checked := (records S h).support T nz
        exact ⟨checked.1,checked.2.2.2⟩
    · exact (nz (by rw [omitRow S valid]; rfl)).elim
  · intro C small
    rw [degree_assembled rFixed rSites separate z keep omitRow C]
    have eq := Finset.sum_congr (s₁ := sites) rfl (fun S hs => congrArg
      (fun row : Weights (Fin n) => (signedDegree Finset.univ (k+1) row C:ℝ)) (active S (Finset.mem_union_right _ hs)))
    rw [eq]
    exact degreeBound C small

  · intro S hs
    rw [active S (Finset.mem_union_right _ (subset hs)),fr S (subset hs)]
    exact stable S hs
  · intro S hs
    exact ite_eq_right (fun ht => Finset.disjoint_left.mp separate hs ht)
  · intro C small
    have eq : variableDegree U (k+1) sites z newFresh C=variableDegree U (k+1) sites v W C :=
      Finset.sum_congr rfl fun S hs => by rw [active S (Finset.mem_union_right _ hs),fr S hs]
    rw [eq]
    exact varCap C small

theorem uniform_physical_level (k M : ℕ) (K : ℝ) (hK : 0≤K) :
    ∃ L : ℕ, 1≤L ∧ ∃ cap : ℕ→ℝ, (∀ j, 0<cap j) ∧ ∃ δ₀ : ℝ, 0<δ₀ ∧ ∃ n₀ : ℕ,
    ∀ n≥n₀, ∀ (fixed sites : Finset (Finset (Fin n))), fixed⊆ordinary n (k+1) →
    sites⊆ordinary n (k+1) → Disjoint fixed sites →
    ∀ (good : Finset (Fin n)→Prop) [DecidablePred good], ∀ δ : ℝ, δ≤δ₀ →
    (∀ C : Finset (Fin n), C.card<k+1 → good C →
      ((Finset.univ.filter (fun x => x∉C ∧ ¬good (insert x C))).card:ℝ)≤δ*n) →
    ∀ P : Finset (Fin n)→Weights (Fin n),
      (∀ T∈ordinary n k, mass Finset.univ k (P T)≤M) →
      (∀ T∈ordinary n k, ∀ I : Finset (Fin n), I.card<k →
        project Finset.univ k (P T) I=subfaceSum P T I.card I) →
      (∀ T∈ordinary n k, ∀ I∈ordinary n k, P T I≠0 → ∀ C⊆I, good C) →
      (∀ S∈fixed, ∀ C⊆S, good C) → (∀ S∈fixed, ∀ T⊂S, P T=unitRow T) →
      (∀ C : Finset (Fin n), C.card≤k →
        (∑ T∈ordinary n k, (signedDegree Finset.univ k (P T) C:ℝ)) ≤ K*(n:ℝ)^(k-C.card)) →
      ∃ v W, PhysicalRank n k L cap P fixed sites good v W := by
  obtain ⟨L,one,cap,pos,δ₀,dp,n₀,fill⟩ := uniform_refill_level k M K hK
  refine ⟨L,one,cap,pos,δ₀,dp,n₀,?_⟩
  intro n hn fixed sites rf rs dis good _ δ hδ miss P massP proj valid fg units low
  obtain ⟨v,W,rank,_⟩ := fill n hn fixed sites rf rs dis good δ hδ miss P massP proj valid fg units low
    ∅ (Finset.empty_subset _) unitRow (fun _ => ∅) (by simp) (fun _ _ => rfl) (by
      intro C _
      simp only [variableDegree,Finset.sum_empty,Nat.cast_zero]
      have nonneg := (pos C.card).le
      positivity)
  exact ⟨v,W,rank⟩

/-- When all direct predecessor rows of S survive unchanged and none of its
support faces contains an explicitly deleted set, its original record remains
valid on the new good complex. Its old ground and its physical private labels
do not have to be reselected. -/
theorem LevelRecord.rebase {n k L : ℕ} (U S : Finset (Fin n)) (size : S.card=k+1)
    (P next : Finset (Fin n)→Weights (Fin n)) (good : Finset (Fin n)→Prop)
    (v : Weights (Fin n)) (W : Finset (Fin n))
    (prev : LevelRecord U (boundaryGround U k S P) S P k L good v W)
    (same : ∀ T⊂S, next T=P T)
    (nextGood : Finset (Fin n)→Prop) (valid : ∀ B, v B≠0 → ∀ C⊆B, nextGood C) :
    LevelRecord U (boundaryGround U k S next) S next k L nextGood v W := by
  have sumEq (j : ℕ) (lt : j<k+1) : subfaceSum next S j=subfaceSum P S j := by
    funext I
    apply Finset.sum_congr rfl
    intro T hT
    obtain ⟨sub,sz⟩ := Finset.mem_powersetCard.mp hT
    rw [same T (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => by rw [eq,size] at sz; omega⟩)]
  have eq : boundaryGround U k S next=boundaryGround U k S P := by
    simp only [boundaryGround,sumEq k (Nat.lt_succ_self k)]
  refine ⟨fun I sub lt => (prev.project_eq I sub lt).trans (congrFun (sumEq _ lt).symm I),
    prev.short,eq ▸ prev.disjoint,prev.inside,?_⟩
  intro B nz
  obtain ⟨sz,fr,⟨T,ht,I,hi,parent,inc⟩,_⟩ := prev.support B nz
  have t := Finset.mem_powersetCard.mp ht
  have lt : T⊂S := Finset.ssubset_iff_subset_ne.mpr ⟨t.1,fun eq => by have sc := t.2; rw [eq,size] at sc; omega⟩
  exact ⟨sz,fr,⟨T,ht,I,hi,by simpa only [same T lt] using parent,inc⟩,
    valid B nz⟩

theorem LevelRecord.after_discards {n k L : ℕ} (U S : Finset (Fin n)) (size : S.card=k+1)
    (P next : Finset (Fin n)→Weights (Fin n)) (good : Finset (Fin n)→Prop)
    (v : Weights (Fin n)) (W : Finset (Fin n))
    (prev : LevelRecord U (boundaryGround U k S P) S P k L good v W)
    (same : ∀ T⊂S, next T=P T) (drops : Finset (Finset (Fin n)))
    (untouched : ∀ B, v B≠0 → ∀ D∈drops, ¬D⊆B) :
    LevelRecord U (boundaryGround U k S next) S next k L
      (fun C => good C ∧ ∀ D∈drops, ¬D⊆C) v W := by
  apply prev.rebase U S size P next good v W same
  intro B nz C sub
  exact ⟨(prev.support B nz).2.2.2 C sub,fun D hd dc => untouched B nz D hd (dc.trans sub)⟩

end DesignThresholds.Template.Signed
