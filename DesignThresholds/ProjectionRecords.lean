module

public import DesignThresholds.BoundedFilling
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! Signed arrays assigned to abstract sets in the ordinary template. -/
noncomputable section
namespace DesignThresholds.Template.Signed
universe u v
variable {V : Type u} {A : Type v} [DecidableEq V] [DecidableEq A]

/-- Restrict to the indicated physical rank, vanishing at every other input. -/
def trim (U : Finset V) (k : ℕ) (x : Weights V) : Weights V :=
  fun T => if T ∈ U.powersetCard k then x T else 0

theorem project_trim {U L : Finset V} (inc : L ⊆ U) (k : ℕ) (x : Weights V) (I : Finset V) :
    project U k (trim L k x) I = project L k x I := by
  rw [← project_extend L U inc k x I]
  apply Finset.sum_congr rfl
  intro T hT
  simp [trim,extend,(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2,Finset.mem_powersetCard]

private theorem mass_trim {U L : Finset V} (inc : L ⊆ U) (k : ℕ) (x : Weights V) :
    mass U k (trim L k x) = mass L k x := by
  classical
  have sub : L.powersetCard k ⊆ U.powersetCard k := fun T h => Finset.mem_powersetCard.mpr
    ⟨(Finset.mem_powersetCard.mp h).1.trans inc,(Finset.mem_powersetCard.mp h).2⟩
  have eq := Finset.sum_subset (f := fun T => ((trim L k x) T).natAbs) sub (fun T _ ht => by simp [trim,ht])
  exact eq.symm.trans (Finset.sum_congr rfl fun T ht => by simp [trim,ht])

private theorem projection_off {U I : Finset V} (off : ¬ I ⊆ U) (k : ℕ) (x : Weights V) :
    project U k x I = 0 := by
  apply Finset.sum_eq_zero
  intro T hT
  exact (off ((Finset.mem_filter.mp hT).2.trans (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).1)).elim

/-- Construct one record from an old-respecting filling of the preceding
boundary sum. The output is zero off its own bounded local universe. -/
theorem record_of_filling (U O W : Finset V) (S : Finset A) (P : Finset A → Weights V)
    {k : ℕ} (hS : S.card = k+1) (inside : O ∪ W ⊆ U)
    (prior : ∀ I ⊆ U, I.card < k → ∀ T ∈ S.powersetCard k, project U k (P T) I = subfaceSum P T I.card I)
    (olds : ∀ I ∈ U.powersetCard k, subfaceSum P S k I ≠ 0 → I ⊆ O)
    (z : Weights V) (filled : OldFilling O W (k+1) k (subfaceSum P S k) z) :
    let v := trim (O ∪ W) (k+1) z
    (∀ I ⊆ U, I.card < k+1 → project U (k+1) v I = subfaceSum P S I.card I) ∧
      mass U (k+1) v = mass (O ∪ W) (k+1) z ∧
      ∀ B, v B ≠ 0 → B.card = k+1 ∧ B ⊆ O ∪ W ∧ (B ∩ W).Nonempty ∧
        ∃ T ∈ S.powersetCard k, ∃ I ∈ O.powersetCard k, P T I ≠ 0 ∧ B \ W ⊆ I := by
  classical
  intro v
  refine ⟨all_projections_next U S P hS v prior ?_,mass_trim inside _ _,?_⟩
  · intro I hI
    rw [show v = trim (O ∪ W) (k+1) z from rfl,project_trim inside]
    by_cases sub : I ⊆ O ∪ W
    · rw [filled.1 I (Finset.mem_powersetCard.mpr ⟨sub,(Finset.mem_powersetCard.mp hI).2⟩)]
      by_cases old : I ⊆ O
      · exact ite_eq_left old
      · have zero : subfaceSum P S k I = 0 := by_contra fun nz => old (olds I hI nz)
        simp [extend,old,zero]
    · rw [projection_off sub]
      exact (by_contra fun nz => sub ((olds I hI (Ne.symm nz)).trans Finset.subset_union_left))
  · intro B nonzero
    have bmem : B ∈ (O ∪ W).powersetCard (k+1) := by
      by_contra h
      exact nonzero (ite_eq_right h)
    have nz : z B ≠ 0 := by simpa only [v,trim,ite_eq_left bmem] using nonzero
    obtain ⟨I,hI,hZ,subI⟩ := filled.2 B bmem nz
    obtain ⟨T,hT,ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hZ
    obtain ⟨sub,size⟩ := Finset.mem_powersetCard.mp bmem
    have off : B \ W ⊆ I := by
      intro b hb
      obtain ⟨inB,outW⟩ := Finset.mem_sdiff.mp hb
      exact subI (Finset.mem_inter.mpr ⟨inB,(Finset.mem_union.mp (sub inB)).resolve_right outW⟩)
    refine ⟨size,sub,?_,T,hT,I,hI,ht,off⟩
    by_contra empty
    have e := Finset.not_nonempty_iff_eq_empty.mp empty
    have c := Finset.card_sdiff_add_card_inter B W
    have small := Finset.card_le_card off
    rw [e,Finset.card_empty,Nat.add_zero,size] at c
    rw [(Finset.mem_powersetCard.mp hI).2,c] at small
    omega

private theorem abs_sum {X : Type*} (T : Finset X) (x : X → ℤ) :
    (∑ i ∈ T, x i).natAbs ≤ ∑ i ∈ T, (x i).natAbs := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add_left ih _)

omit [DecidableEq V] [DecidableEq A] in
private theorem target_mass (U : Finset V) (S : Finset A) (P : Finset A → Weights V) {k M : ℕ}
    (size : S.card = k+1) (budget : ∀ T ∈ S.powersetCard k, mass U k (P T) ≤ M) :
    mass U k (subfaceSum P S k) ≤ (k+1)*M := by
  unfold mass subfaceSum
  apply (Finset.sum_le_sum (fun I (_ : I ∈ U.powersetCard k) => abs_sum (S.powersetCard k) (fun T => P T I))).trans
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum budget).trans_eq (by simp [size,Nat.choose_succ_self_right])

/-- The old physical vertices needed by the boundary sum after cancellation. -/
def boundaryGround (U : Finset V) (k : ℕ) (S : Finset A) (P : Finset A→Weights V) :=
  ((U.powersetCard k).filter (fun I => subfaceSum P S k I ≠ 0)).biUnion id

/-- Prepare a bounded signed pattern before choosing the physical placement
of its fresh variables. The mass cap precedes every abstract and physical type.
The temporary fresh set need only avoid the old vertices of this pattern. -/
theorem record_pattern_uniform (k M : ℕ) : ∃ L : ℕ, ∀ {V : Type u} [DecidableEq V] {A : Type v} [DecidableEq A],
    ∀ (U : Finset V) (S : Finset A) (P : Finset A → Weights V), S.card=k+1 →
    (∀ T∈S.powersetCard k, mass U k (P T)≤M) →
    (∀ I⊆U, I.card<k → ∀ T∈S.powersetCard k, project U k (P T) I=subfaceSum P T I.card I) →
    let O := boundaryGround U k S P
    O⊆U ∧ O.card≤((k+1)*M)*k ∧ (∀ I∈U.powersetCard k, subfaceSum P S k I≠0 → I⊆O) ∧
      ∀ W : Finset V, Disjoint O W → W.card=(k+1)+k →
        ∃ z, OldFilling O W (k+1) k (subfaceSum P S k) z ∧ mass (O∪W) (k+1) z≤L := by
  classical
  let C := (k+1)*M
  obtain ⟨L,short⟩ := bounded_old_filling_uniform.{u} (Nat.lt_succ_self k) (C*k) C
  refine ⟨L,?_⟩
  intro V _ A _ U S P sz budget prior
  let x := subfaceSum P S k
  let supp := (U.powersetCard k).filter (x · ≠ 0)
  let O := supp.biUnion id
  have rows (I : Finset V) (hi : I ∈ supp) := Finset.mem_filter.mp hi
  have iu (I : Finset V) (hi : I ∈ supp) := Finset.mem_powersetCard.mp (rows I hi).1
  have old : O ⊆ U := fun v hv => by
    obtain ⟨I,hi,hv⟩ := Finset.mem_biUnion.mp hv
    exact (iu I hi).1 hv
  have oldContains (I : Finset V) (hi : I ∈ U.powersetCard k) (nz : x I ≠ 0) : I ⊆ O :=
    Finset.subset_biUnion_of_mem id (Finset.mem_filter.mpr ⟨hi,nz⟩)
  have total : mass U k x ≤ C := target_mass U S P sz budget
  have cap : supp.card ≤ C := by
    rw [Finset.card_eq_sum_ones]
    exact (Finset.sum_le_sum (fun I hi => Int.natAbs_pos.mpr (rows I hi).2)).trans
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (by intros; exact Nat.zero_le _)).trans total)
  have oldCap : O.card ≤ C*k :=
    (Finset.card_biUnion_le ..).trans ((Finset.sum_const_nat (fun I hi => (iu I hi).2)).le.trans (Nat.mul_le_mul_right k cap))
  have previous := divisible_next U S P sz prior
  have div : Divisible O (k+1) k x := by
    intro I hi hI
    have eq : project U k x I = project U k (extend O x) I := Finset.sum_congr rfl fun T ht => by
      by_cases ho : T ⊆ O
      · exact (ite_eq_left ho).symm
      · have z : x T = 0 := by_contra fun nz => ho (oldContains T (Finset.mem_filter.mp ht).1 nz)
        simp [extend,ho,z]
    rw [project_extend O U old] at eq
    rw [← eq]
    exact previous I (hi.trans old) hI
  have bound (I : Finset V) (hi : I ∈ O.powersetCard k) : (x I).natAbs ≤ C := by
    have inc := Finset.mem_powersetCard.mp hi
    exact (Finset.single_le_sum (f := fun T => (x T).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_powersetCard.mpr ⟨inc.1.trans old,inc.2⟩)).trans total
  exact ⟨old,oldCap,oldContains,fun W dis freshCap => short O W oldCap dis freshCap x div bound⟩

/-- One nonidentity ordinary record. Its multiplicity is bounded before the
abstract index, physical labels and preceding records are chosen. The (2k+1)
fresh labels may be any labels disjoint from the relevant parent supports. -/
theorem next_record_uniform (k M : ℕ) : ∃ L : ℕ, ∀ {V : Type u} [DecidableEq V] {A : Type v} [DecidableEq A],
    ∀ (U W : Finset V) (S : Finset A) (P : Finset A → Weights V),
    S.card = k+1 → W ⊆ U → W.card = (k+1)+k →
    (∀ T ∈ S.powersetCard k, mass U k (P T) ≤ M) →
    (∀ T ∈ S.powersetCard k, ∀ I ∈ U.powersetCard k, P T I ≠ 0 → Disjoint I W) →
    (∀ I ⊆ U, I.card < k → ∀ T ∈ S.powersetCard k, project U k (P T) I = subfaceSum P T I.card I) →
    ∃ v : Weights V, (∀ I ⊆ U, I.card < k+1 → project U (k+1) v I = subfaceSum P S I.card I) ∧
      mass U (k+1) v ≤ L ∧ ∀ B, v B ≠ 0 → B.card = k+1 ∧ B ⊆ U ∧ (B ∩ W).Nonempty ∧
        ∃ T ∈ S.powersetCard k, ∃ I ∈ U.powersetCard k, P T I ≠ 0 ∧ B \ W ⊆ I := by
  classical
  obtain ⟨L,prepare⟩ := record_pattern_uniform.{u,v} k M
  refine ⟨L,?_⟩
  intro V _ A _ U W S P sz inside freshCap budget fresh prior
  let O := boundaryGround U k S P
  obtain ⟨old,_,oldContains,raw⟩ := prepare U S P sz budget prior
  have insideO : O ∪ W ⊆ U := Finset.union_subset old inside
  have dis : Disjoint O W := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨I,hi,loc⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨hs,nz⟩ := Finset.mem_filter.mp hi
    obtain ⟨T,hT,nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
    exact Finset.disjoint_left.mp (fresh T hT I hs nonzero) loc hw
  obtain ⟨z,fill,weight⟩ := raw W dis freshCap
  obtain ⟨proj,meq,support⟩ := record_of_filling U O W S P sz insideO prior oldContains z fill
  refine ⟨_,proj,meq.le.trans weight,?_⟩
  intro B nz
  obtain ⟨size,sub,fr,T,hT,I,hI,nonzero,le⟩ := support B nz
  have inc := Finset.mem_powersetCard.mp hI
  exact ⟨size,sub.trans insideO,fr,T,hT,I,Finset.mem_powersetCard.mpr ⟨inc.1.trans old,inc.2⟩,nonzero,le⟩

/-- Specialization to fixed label types. -/
theorem next_record (k M : ℕ) : ∃ L : ℕ, ∀ (U W : Finset V) (S : Finset A) (P : Finset A → Weights V),
    S.card = k+1 → W ⊆ U → W.card = (k+1)+k →
    (∀ T ∈ S.powersetCard k, mass U k (P T) ≤ M) →
    (∀ T ∈ S.powersetCard k, ∀ I ∈ U.powersetCard k, P T I ≠ 0 → Disjoint I W) →
    (∀ I ⊆ U, I.card < k → ∀ T ∈ S.powersetCard k, project U k (P T) I = subfaceSum P T I.card I) →
    ∃ v : Weights V, (∀ I ⊆ U, I.card < k+1 → project U (k+1) v I = subfaceSum P S I.card I) ∧
      mass U (k+1) v ≤ L ∧ ∀ B, v B ≠ 0 → B.card = k+1 ∧ B ⊆ U ∧ (B ∩ W).Nonempty ∧
        ∃ T ∈ S.powersetCard k, ∃ I ∈ U.powersetCard k, P T I ≠ 0 ∧ B \ W ⊆ I := by
  obtain ⟨L,build⟩ := next_record_uniform.{u,v} k M
  exact ⟨L,build⟩

end DesignThresholds.Template.Signed
