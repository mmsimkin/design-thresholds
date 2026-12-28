module

public import DesignThresholds.PartiteSuccessorAt

@[expose] public section

/-! Simultaneous sparse placement at a partite lower rank. The retained
records and their exact private ground stay fixed throughout the refill. -/
noncomputable section
namespace DesignThresholds.PartiteLift
open Finset Template.Signed Replacement
open scoped Classical
variable {q r n k : ℕ}

private theorem physical_rank {fixed : Finset (Physical q n)} {j} (rank : fixed⊆partite q n j) :
    fixed⊆univ.powersetCard j := fun _ h=>mem_powersetCard.mpr ⟨subset_univ _,(mem_partite.mp (rank h)).1⟩

theorem stage_load (fixed sites : Finset (Physical q n)) (fx : fixed⊆partite q n (k+1)) (sx : sites⊆partite q n (k+1))
    (P v : RecordMap q n) (fresh : Physical q n→Physical q n) (G : Set (Physical q n)) {width : ℕ}
    (records : ∀S∈sites,LocalRecord P S G k width (v S) (fresh S))
    {K : ℝ} (nn : 0≤K) (qp : 0<q) (np : 0<n)
    (lower : ∀T : Physical q n,T.card≤k → (∑ S∈partite q n k,(signedDegree univ k (P S) T:ℝ))≤K*(n:ℝ)^(k-T.card))
    (B : ℕ→ℝ) (cover : ∀ j,2*((q:ℝ)^(k+1)+K*q*width+width)≤B j)
    (varCap : ∀T : Physical q n,T.card≤k+1 →
      (variableDegree univ (k+1) sites (fun S=>v S) fresh T:ℝ)≤B T.card*(n:ℝ)^(k+1-T.card)/2+width)
    (C : Physical q n) (small : C.card≤k+1) :
    ((through Sigma.fst (levelOccurrences univ (k+1) fixed sites (fun S=>v S)) C).card:ℝ)≤B C.card*(n:ℝ)^(k+1-C.card) := by
  have old := old_load P v fresh sites sx G records (α:=(q:ℝ)) (η:=1) nn (Nat.cast_nonneg _) zero_le_one
    (fun T hT=>by simpa only [mul_one,Nat.cast_mul] using Nat.cast_le (α:=ℝ).mpr (extensions sites sx T (mem_partite.mp hT).1)) lower C
  simp only [mul_one] at old
  have ident := identity_bound fixed fx qp C small
  have pow : 1≤(n:ℝ)^(k+1-C.card) := one_le_pow₀ (by exact_mod_cast np)
  have cap := mul_le_mul_of_nonneg_right (cover C.card) (zero_le_one.trans pow)
  have widthLe := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) width) pow
  have var := varCap C small
  rw [degree_levelOccurrences _ _ _ _ _ (physical_rank fx),split_signedDegree _ _ _ _ fresh,Nat.cast_add,Nat.cast_add]
  rw [Nat.cast_sum]
  linarith only [old,ident,cap,widthLe,var]

/-- Refill every unfinished site of a single lower rank. The closed and
unchanged seeded records may come from any earlier repair history. -/
theorem refill_level (fixed sites seed : Finset (Physical q n)) (subset : seed⊆sites)
    (fx : fixed⊆partite q n (k+1)) (sx : sites⊆partite q n (k+1))
    (P : RecordMap q n) (G : Set (Physical q n)) {M : ℕ} (low : Prior k M P G)
    {labels n₀ : ℕ} {B : ℕ→ℝ} {K δ δ₀ ε₀ : ℝ} (nn : 0≤K)
    (cal : PlacementCalibration (k+1) ((2^(k+1)*M)*2^(k+1)) labels (2^(k+1)*M)
      ((q:ℝ)^(k+1)+K*q*(2^(k+1)*M)) 0 B δ₀ ε₀ n₀)
    (kr : k+1<r) (rq : r<q) (hn : n₀≤n) (small : δ≤δ₀) (space : (2^(k+1)*M)*(k+1)+q≤labels)
    (legal : ∀T∈G,T∈partite q n T.card)
    (missing : ∀T∈G,T.card+1<r → ∀i:Fin q,i∉T.image Prod.fst →
      ((Robust.missing G (partite q n) T (Bulk.Partite.part n i)).card:ℝ)≤δ*n)
    (lower : ∀T : Physical q n,T.card≤k → (∑ S∈partite q n k,(signedDegree univ k (P S) T:ℝ))≤K*(n:ℝ)^(k-T.card))
    (saved : RecordMap q n) (priorFresh : Physical q n→Physical q n)
    (previous : ∀S∈seed,LocalRecord P S G k (2^(k+1)*M) (saved S) (priorFresh S))
    (budget : ∀T : Physical q n,T.card≤k+1 →
      (variableDegree univ (k+1) seed (fun S=>saved S) priorFresh T:ℝ)≤B T.card*(n:ℝ)^(k+1-T.card)/2+(2^(k+1)*M:ℕ)) :
    ∃ v : RecordMap q n, ∃ F : Physical q n→Physical q n,
      (∀S∈sites,LocalRecord P S G k (2^(k+1)*M) (v S) (F S)) ∧
      (∀S∈seed,v S=saved S ∧ F S=priorFresh S) ∧
      (∀T : Physical q n,T.card≤k+1 →
        (variableDegree univ (k+1) sites (fun S=>v S) F T:ℝ)≤B T.card*(n:ℝ)^(k+1-T.card)/2+(2^(k+1)*M:ℕ)) ∧
      ∀T : Physical q n,T.card≤k+1 →
        (degree fixed T:ℝ)+∑S∈sites,(signedDegree univ (k+1) (v S) T:ℝ)≤B T.card*(n:ℝ)^(k+1-T.card) := by
  let width := 2^(k+1)*M
  let valid (H : Finset (Physical q n)) (v : RecordMap q n) (F : Physical q n→Physical q n) :=
    (∀S∈H,LocalRecord P S G k width (v S) (F S)) ∧ (∀S∈seed,v S=saved S ∧ F S=priorFresh S) ∧
    ∀ T : Physical q n,T.card≤k+1 → (variableDegree univ (k+1) H (fun S=>v S) F T:ℝ)≤B T.card*(n:ℝ)^(k+1-T.card)/2+width
  have cov (j) : 2*((q:ℝ)^(k+1)+K*q*width+width)≤B j := by
    simpa only [width,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using cal.covers j
  have build (H : Finset (Physical q n)) (allowed : H⊆sites\seed) : ∃ v F,valid (seed∪H) v F := by
    induction H using Finset.induction_on with
    | empty =>
      rw [union_empty]
      exact ⟨saved,priorFresh,previous,(fun _ _=>⟨rfl,rfl⟩),budget⟩
    | @insert S tail out ih =>
      have tailOk := (subset_insert S tail).trans allowed
      obtain ⟨inS,noSeed⟩ := mem_sdiff.mp (allowed (mem_insert_self ..))
      let H := seed∪tail
      have inc : H⊆sites := union_subset subset (tailOk.trans sdiff_subset)
      have absent : S∉H := fun h=>(mem_union.mp h).elim noSeed out
      obtain ⟨v,F,records,stable,uncap⟩ := ih tailOk
      let current := levelOccurrences univ (k+1) fixed H (fun T=>v T)
      have all := stage_load fixed H fx (inc.trans sx) P v F G records nn (by omega) (cal.large n hn).1 lower B cov uncap
      let O := previousLabels (S.image Prod.fst) (inputs P S)
      obtain ⟨z,fresh,new,apart,test⟩ := make_record P G S (sx inS) low Sigma.fst current cal kr rq hn small le_rfl space
        legal missing (fun t ht=>(mem_powersetCard.mp (mem_sigma.mp ht).1).2) all
      rw [union_insert]
      refine ⟨Function.update v S z,Function.update F S fresh,?_,?_,?_⟩
      · intro T ht
        rcases mem_insert.mp ht with eq|old
        · subst T;simpa only [Function.update_self] using new
        · have ne : T≠S := fun eq=>absent (eq ▸ old)
          simpa only [Function.update_of_ne ne] using records T old
      · intro T ht
        have ne : T≠S := fun eq=>noSeed (eq ▸ ht)
        simpa only [Function.update_of_ne ne] using stable T ht
      · have upd : (fun T=>(Function.update v S z T : Physical q n→ℤ))=Function.update (fun T=>(v T : Physical q n→ℤ)) S (z : Physical q n→ℤ) := by
          funext T
          by_cases eq : T=S
          · subst T;rw [Function.update_self,Function.update_self]
          · rw [Function.update_of_ne eq,Function.update_of_ne eq]
        rw [upd]
        have short : Template.Signed.mass univ (k+1) z≤width := by
          have tsize (t) (ht:t∈z.support) := (typed_card (new.rank t ht)).trans (mem_partite.mp (sx inS)).2
          exact_mod_cast (signed_mass z tsize).le.trans new.cost
        apply variable_invariant_step (F:=fresh) (O:=O) absent (physical_rank fx) _ _ _ short apart _ uncap
        exact fun B nz T sub _ notOld=>test B (Finsupp.mem_support_iff.mpr nz) T sub notOld
  obtain ⟨v,F,proof⟩ := build (sites\seed) Subset.rfl
  rw [union_sdiff_of_subset subset] at proof
  obtain ⟨records,stable,var⟩ := proof
  refine ⟨v,F,records,stable,var,?_⟩
  intro T sz
  have bound := stage_load fixed sites fx sx P v F G records nn (by omega) (cal.large n hn).1 lower B cov var T sz
  simpa only [degree_levelOccurrences _ _ _ _ _ (physical_rank fx),Nat.cast_add,Nat.cast_sum] using bound

end DesignThresholds.PartiteLift
