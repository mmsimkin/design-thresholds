module

public import DesignThresholds.PartiteSuccessorAt

@[expose] public section

/-! Incorporate a completed rank into the signed partite projection hierarchy.
Physical good sites carry their actual identity rows. -/
noncomputable section
namespace DesignThresholds.PartiteLift
open Finset Replacement Template.Signed
open scoped Classical
variable {q n k M : ℕ}

def delta (S : Physical q n) : SignedRows (Fin q) (Fin n) := Finsupp.single S 1

theorem delta_support (S : Physical q n) : (delta S).support={S} :=
  Finsupp.support_single _ (by decide)

theorem delta_mass (S : Physical q n) : mass (delta S)=1 := by
  rw [mass_on _ (S:={S}) (delta_support S).le]
  simp [delta]

theorem delta_marginal (I : Finset (Fin q)) (S : Physical q n) :
    marginal I (delta S)=delta (restrict I S) := by simp [marginal,delta]

theorem restricted_full (S : Physical q n) : restrict (S.image Prod.fst) S=S :=
  filter_true_of_mem (fun _ hv=>mem_image_of_mem Prod.fst hv)

def assignRank (k : ℕ) (G : Set (Physical q n)) (P v : RecordMap q n) : RecordMap q n :=
  fun S=>if S.card=k+1 then (if S∈G then delta S else v S) else P S

def IdentityTo (k : ℕ) (P : RecordMap q n) (G : Set (Physical q n)) : Prop :=
  ∀ j≤k,∀ S∈partite q n j,S∈G → P S=delta S

theorem assemble_prior (P v : RecordMap q n) (F : Physical q n→Physical q n) (G : Set (Physical q n))
    (prior : Prior k M P G) (positive : 1≤M) (ident : IdentityTo k P G)
    (down : ∀S∈G,∀T⊆S,T∈G)
    (rows : ∀S∈partite q n (k+1),S∉G → LocalRecord P S G k (2^(k+1)*M) (v S) (F S)) :
    Prior (k+1) (2^(k+1)*M) (assignRank k G P v) G ∧ IdentityTo (k+1) (assignRank k G P v) G := by
  let P' := assignRank k G P v
  have smaller (T : Physical q n) (size : T.card≤k) : P' T=P T := ite_eq_right (by omega)
  have top {S : Physical q n} (rank:S∈partite q n (k+1)) : P' S=if S∈G then delta S else v S :=
    ite_eq_left (mem_partite.mp rank).1
  have cap : M≤2^(k+1)*M := Nat.le_mul_of_pos_left M (by positivity)
  have support {S : Physical q n} {t} (ht:t∈(delta S).support) : t=S := mem_singleton.mp (delta_support S ▸ ht)
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · intro j sj S hs t ht
    change t∈(P' S).support at ht
    obtain less|eq := lt_or_eq_of_le sj
    · have h := Nat.le_of_lt_succ less
      rw [smaller S ((mem_partite.mp hs).1.le.trans h)] at ht
      exact prior.shape j h S hs t ht
    subst j
    rw [top hs] at ht
    split at ht
    · rw [support ht];exact physical_typed hs
    · exact (rows S hs ‹_›).rank t ht
  · intro j sj S hs I sub
    change marginal I (P' S)=P' (restrict I S)
    have key := restrict_rank hs sub
    have rle := (mem_partite.mp key).1.le.trans (card_le_card sub)
    rw [(mem_partite.mp hs).2] at rle
    obtain less|eq := lt_or_eq_of_le sj
    · have h := Nat.le_of_lt_succ less
      rw [smaller S ((mem_partite.mp hs).1.le.trans h),smaller _ (rle.trans h)]
      exact prior.project j h S hs I sub
    subst j
    rw [top hs]
    by_cases whole : I=S.image Prod.fst
    · subst I
      rw [restricted_full,top hs]
      by_cases live : S∈G
      · simp [live,delta_marginal,restricted_full]
      · simp only [ite_eq_right live]
        exact marginal_self (rows S hs live).rank
    have proper : I.card≤k := Nat.le_of_lt_succ ((card_lt_card (ssubset_of_subset_of_ne sub whole)).trans_eq (mem_partite.mp hs).2)
    rw [smaller _ ((mem_partite.mp key).1.le.trans proper)]
    split
    · rw [delta_marginal,ident _ proper _ key (down S ‹_› _ (filter_subset ..))]
    · simpa only [ite_eq_right whole,inputs] using (rows S hs ‹_›).marginal_eq I sub
  · intro j sj S hs
    change mass (P' S)≤_
    obtain less|eq := lt_or_eq_of_le sj
    · have h := Nat.le_of_lt_succ less
      rw [smaller S ((mem_partite.mp hs).1.le.trans h)]
      exact (prior.cost j h S hs).trans (by exact_mod_cast cap)
    subst j
    rw [top hs]
    split
    · rw [delta_mass];exact_mod_cast positive.trans cap
    · exact (rows S hs ‹_›).cost
  · intro j sj S hs t ht T inc
    change t∈(P' S).support at ht
    obtain less|eq := lt_or_eq_of_le sj
    · have h := Nat.le_of_lt_succ less
      rw [smaller S ((mem_partite.mp hs).1.le.trans h)] at ht
      exact prior.live j h S hs t ht T inc
    subst j
    rw [top hs] at ht
    split at ht
    · exact down S ‹_› T (support ht ▸ inc)
    · exact down t ((rows S hs ‹_›).good t ht) T inc
  · intro j sj S hs clean
    change P' S=delta S
    obtain less|eq := lt_or_eq_of_le sj
    · have h := Nat.le_of_lt_succ less
      rw [smaller S ((mem_partite.mp hs).1.le.trans h)]
      exact ident j h S hs clean
    subst j
    rw [top hs,ite_eq_left clean]

theorem degree_assign (P v : RecordMap q n) (G : Set (Physical q n)) (C : Physical q n) :
    (∑S∈partite q n (k+1),(signedDegree univ (k+1) (assignRank k G P v S) C:ℝ))=
      (degree ((partite q n (k+1)).filter (·∈G)) C:ℝ)+
        ∑S∈(partite q n (k+1)).filter (·∉G),(signedDegree univ (k+1) (v S) C:ℝ) := by
  let pool := partite q n (k+1)
  let g := pool.filter (·∈G)
  let b := pool.filter (·∉G)
  have dis : Disjoint g b := disjoint_left.mpr fun _ a b=>(mem_filter.mp b).2 (mem_filter.mp a).2
  have all : g∪b=pool := filter_union_filter_not_eq .. 
  change (∑S∈pool,_) = (degree g C:ℝ) + ∑ S∈b,_
  conv_lhs => rw [←all, sum_union dis]
  congr 1
  · rw [←Nat.cast_sum]
    apply congrArg Nat.cast
    calc
      _ = ∑ S∈g,if C⊆S then 1 else 0 := by
        apply sum_congr rfl
        intro S hs
        obtain ⟨sz,clean⟩ := mem_filter.mp hs
        have rank := (mem_partite.mp sz).1
        have ok : S∈(univ : Finset (Fin q×Fin n)).powersetCard (k+1) := mem_powersetCard.mpr ⟨subset_univ _,rank⟩
        simp only [assignRank,ite_eq_left rank,ite_eq_left clean]
        have unit : (delta S : Physical q n→ℤ)=unitRow S := by
          funext t
          by_cases eq : t=S
          · simp [eq,delta,unitRow]
          · simp [eq,delta,unitRow]
        rw [unit]
        exact Template.Signed.unit_degree ok C
      _ = _ := by rw [←sum_filter];simp [degree]
  · apply sum_congr rfl
    intro S hs
    obtain ⟨sz,bad⟩ := mem_filter.mp hs
    simp only [assignRank,ite_eq_left (mem_partite.mp sz).1,ite_eq_right bad]

theorem LocalRecord.rebase {P P' : RecordMap q n} {S : Physical q n} {G G' : Set (Physical q n)}
    {width} {v : SignedRows (Fin q) (Fin n)} {F : Physical q n}
    (rank : S∈partite q n (k+1)) (was : LocalRecord P S G k width v F)
    (same : ∀T⊆S,T.card≤k → P' T=P T) (live : ∀t∈v.support,t∈G') :
    LocalRecord P' S G' k width v F := by
  have before (I) (sub:I⊆S.image Prod.fst) (small:I.card≤k) : inputs P' S I=inputs P S I := by
    apply same _ (filter_subset ..)
    exact (mem_partite.mp (restrict_rank rank sub)).1.le.trans small
  refine ⟨?_,?_,was.cost,was.rank,live,?_⟩
  · intro I sub
    by_cases eq : I=S.image Prod.fst
    · simpa only [ite_eq_left eq] using was.marginal_eq I sub
    · have sz := (card_lt_card (ssubset_of_subset_of_ne sub eq)).trans_eq (mem_partite.mp rank).2
      rw [ite_eq_right eq,before I sub (by omega)]
      simpa only [ite_eq_right eq] using was.marginal_eq I sub
  · intro j sj
    rw [was.inclusion_eq j sj]
    exact sum_congr rfl fun I hi=>(before I (mem_powersetCard.mp hi).1 (by rw [(mem_powersetCard.mp hi).2];omega)).symm
  · intro t ht
    obtain ⟨T,sz,sub,u,hu,us,inside⟩ := was.owner t ht
    exact ⟨T,sz,sub,u,(same _ sub (mem_partite.mp sz).1.le).symm ▸ hu,us,inside⟩

end DesignThresholds.PartiteLift
