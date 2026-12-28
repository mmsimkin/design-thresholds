module

public import DesignThresholds.PartiteAssemble
public import DesignThresholds.PartiteRefillLevel

@[expose] public section

/-! A partite lower-rank service calibrated before the ambient size and
every repair. Saved private labels and coefficients remain fixed wherever
the abstract site and its parents survive. -/
noncomputable section
namespace DesignThresholds.PartiteLift
open Finset Replacement Template.Signed
open scoped Classical

structure LowerHost (q r n : ℕ) (δ : ℝ) (G : Set (Physical q n)) : Prop where
  empty : ∅∈G
  down : ∀S∈G,∀T⊆S,T∈G
  legal : ∀T∈G,T∈partite q n T.card
  missing : ∀T∈G,T.card+1<r → ∀i:Fin q,i∉T.image Prod.fst →
    ((Robust.missing G (partite q n) T (Bulk.Partite.part n i)).card:ℝ)≤δ*n

abbrev Grounds (q n : ℕ) := Physical q n→Physical q n
abbrev HistoryClaim (q : ℕ) := ∀ {n : ℕ}, Set (Physical q n) → RecordMap q n → Grounds q n → Prop

def fixedSites {q n} (k : ℕ) (G : Set (Physical q n)) := (partite q n (k+1)).filter (·∈G)
def otherSites {q n} (k : ℕ) (G : Set (Physical q n)) := (partite q n (k+1)).filter (·∉G)

structure Saved {q n} (k M : ℕ) (B : ℕ→ℝ) (G : Set (Physical q n)) (a v : RecordMap q n) (f : Grounds q n) : Prop where
  rows : ∀S∈otherSites k G,LocalRecord a S G k M (v S) (f S)
  budget : ∀T : Physical q n,T.card≤k+1 →
    (variableDegree univ (k+1) (otherSites k G) (fun S=>v S) f T:ℝ)≤B T.card*(n:ℝ)^(k+1-T.card)/2+M
  total : ∀T : Physical q n,T.card≤k+1 →
    (degree (fixedSites k G) T:ℝ)+∑S∈otherSites k G,(signedDegree univ (k+1) (v S) T:ℝ)≤B T.card*(n:ℝ)^(k+1-T.card)

def assignFresh {q n} (k : ℕ) (G : Set (Physical q n)) (old new : Grounds q n) : Grounds q n :=
  fun S=>if S.card=k+1 then (if S∈G then ∅ else new S) else old S

def nextClaim {q} (lower : HistoryClaim q) (k M : ℕ) (B : ℕ→ℝ) : HistoryClaim q :=
  fun G P F=>∃a f v g,lower G a f ∧ Saved k M B G a v g ∧ (∀S∈G,∀T⊆S,T∈G) ∧ P=assignRank k G a v ∧ F=assignFresh k G f g

structure LowerService (q r k M : ℕ) (K δ₀ : ℝ) (n₀ : ℕ) where
  saved : HistoryClaim q
  prior : ∀ {n} {G : Set (Physical q n)} {P F},saved G P F → Prior k M P G
  units : ∀ {n} {G : Set (Physical q n)} {P F},saved G P F → IdentityTo k P G
  degrees : ∀ {n} {G : Set (Physical q n)} {P F},saved G P F → ∀j≤k,∀T : Physical q n,T.card≤j →
    (∑S∈partite q n j,(signedDegree univ j (P S) T:ℝ))≤K*(n:ℝ)^(j-T.card)
  start : ∀ {n},n₀≤n → ∀ {δ},δ≤δ₀ → ∀G : Set (Physical q n),LowerHost q r n δ G → ∃P F,saved G P F
  repair : ∀ {n},n₀≤n → ∀ {δ},δ≤δ₀ → ∀(G H : Set (Physical q n)) (P : RecordMap q n) (F : Grounds q n),
    saved G P F → H⊆G → LowerHost q r n δ H → ∀keep : Set (Physical q n),
    (∀S∈keep,∀T⊆S,T∈keep) → (∀j≤k,∀S∈partite q n j,S∈keep → ∀t∈(P S).support,t∈H) →
    ∃P' F',saved H P' F' ∧ ∀j≤k,∀S∈partite q n j,S∈keep → P' S=P S ∧ F' S=F S

private theorem at_zero (q n : ℕ) : partite q n 0={∅} := by ext S;simp

private def zero_service (q r : ℕ) : LowerService q r 0 1 1 1 0 where
  saved := fun G P F=>∅∈G ∧ P=delta ∧ F=fun _=>∅
  prior := by
    rintro n G P F ⟨empty,rfl,rfl⟩
    constructor
    · rintro j sj S hs t ht
      have rank := physical_typed hs
      rw [delta_support,mem_singleton] at ht
      exact ht ▸ rank
    · rintro j sj S hs I sub
      exact delta_marginal .. 
    · rintro j sj S hs
      simp [delta_mass]
    · rintro j sj S hs t ht T sub
      have eq : S=∅ := card_eq_zero.mp (by have := (mem_partite.mp hs).1;omega)
      rw [delta_support,mem_singleton,eq] at ht
      simpa only [subset_empty.mp (ht ▸ sub)] using empty
  units := by rintro n G P F ⟨_,rfl,rfl⟩;exact fun _ _ _ _ _=>rfl
  degrees := by
    rintro n G P F ⟨_,rfl,rfl⟩ j sj T ht
    obtain rfl : j=0 := by omega
    have eq : T=∅ := card_eq_zero.mp (by omega)
    rw [at_zero]
    simp [eq,signedDegree,star,delta]
  start := by
    rintro n hn δ hd G host
    exact ⟨_,_,host.empty,rfl,rfl⟩
  repair := by
    rintro n hn δ hd G H P F ⟨_,rfl,rfl⟩ inc host keep down alive
    exact ⟨_,_,⟨host.empty,rfl,rfl⟩,fun _ _ _ _ _=>⟨rfl,rfl⟩⟩


theorem lower_service (q r k : ℕ) (below : k<r) (rq : r<q) :
    ∃ M : ℕ,1≤M ∧ ∃K : ℝ,0<K ∧ ∃δ₀ : ℝ,0<δ₀ ∧ ∃ n₀ : ℕ,Nonempty (LowerService q r k M K δ₀ n₀) := by
  induction k with
  | zero => exact ⟨1,le_rfl,1,zero_lt_one,1,zero_lt_one,0,⟨zero_service q r⟩⟩
  | succ k ih =>
    obtain ⟨M,pos,K,hK,δ₁,dpos,n₁,⟨lower⟩⟩ := ih (by omega)
    let w := 2^(k+1)*M
    let labels := w*(k+1)+q
    let cost : ℝ := (q:ℝ)^(k+1)+K*q*w
    have cost0 : 0≤cost := by dsimp [cost];positivity
    obtain ⟨B,δ₂,dq,ε,_,n₂,cal⟩ := choose_placement_constants (k+1) (w*2^(k+1)) labels w cost 0 cost0 le_rfl
    let K' := max K (∑ j∈range (k+2),B j)
    have maxB (j) (hj:j≤k+1) : B j≤K' :=
      (single_le_sum (fun i _=>(cal.positive i).le) (mem_range.mpr (by omega : j<k+2))).trans (le_max_right ..)
    have wp : 1≤w := pos.trans (Nat.le_mul_of_pos_left M (by positivity))
    have fill {n} (large : n₂≤n) {δ} (small : δ≤δ₂) (G : Set (Physical q n)) (host : LowerHost q r n δ G)
        (a : RecordMap q n) (f : Grounds q n) (prev : lower.saved G a f)
        (seed : Finset (Physical q n)) (inc : seed⊆otherSites k G) (v : RecordMap q n) (g : Grounds q n)
        (ok : ∀S∈seed,LocalRecord a S G k w (v S) (g S))
        (cap : ∀T : Physical q n,T.card≤k+1 →
          (variableDegree univ (k+1) seed (fun S=>v S) g T:ℝ)≤B T.card*(n:ℝ)^(k+1-T.card)/2+w) :
        ∃ v' g',Saved k w B G a v' g' ∧ ∀S∈seed,v' S=v S ∧ g' S=g S := by
      obtain ⟨v',g',all,same,budget,total⟩ := refill_level (fixedSites k G) (otherSites k G) seed inc
        (filter_subset ..) (filter_subset ..) a G (lower.prior prev) hK.le (by simpa only [cost,w,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using cal)
        below rq large small (by exact le_rfl) host.legal host.missing (lower.degrees prev k le_rfl) v g ok cap
      exact ⟨v',g',⟨all,budget,total⟩,same⟩
    refine ⟨w,wp,K',(cal.positive 0).trans_le (maxB _ (by omega)),min δ₁ δ₂,lt_min dpos dq,max n₁ n₂,⟨⟨nextClaim lower.saved k w B,?_,?_,?_,?_,?_⟩⟩⟩
    · rintro n G _ _ ⟨a,f,v,g,prev,rank,down,rfl,rfl⟩
      exact (assemble_prior a v g G (lower.prior prev) pos (lower.units prev) down (fun S hs no=>rank.rows S (mem_filter.mpr ⟨hs,no⟩))).1
    · rintro n G _ _ ⟨a,f,v,g,prev,rank,down,rfl,rfl⟩
      exact (assemble_prior a v g G (lower.prior prev) pos (lower.units prev) down (fun S hs no=>rank.rows S (mem_filter.mpr ⟨hs,no⟩))).2
    · rintro n G _ _ ⟨a,f,v,g,prev,rank,down,rfl,rfl⟩ j sj T small
      obtain less|eq := lt_or_eq_of_le sj
      · have unchanged : ∀S∈partite q n j, assignRank k G a v S=a S := fun S hs=>ite_eq_right (by rw [(mem_partite.mp hs).1];omega)
        rw [sum_congr rfl (fun S hs=>congrArg (fun z : SignedRows (Fin q) (Fin n)=>(signedDegree univ j z T:ℝ)) (unchanged S hs))]
        exact (lower.degrees prev j (by omega) T small).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
      subst j
      rw [degree_assign]
      exact (rank.total T small).trans (mul_le_mul_of_nonneg_right (maxB _ small) (by positivity))
    · intro n large δ small G host
      obtain ⟨a,f,prev⟩ := lower.start ((le_max_left ..).trans large) (small.trans (min_le_left ..)) G host
      obtain ⟨v,g,rank,_⟩ := fill ((le_max_right ..).trans large) (small.trans (min_le_right ..)) G host a f prev ∅ (empty_subset _) a f (by simp) (by
        intro C _
        simp only [variableDegree,sum_empty,Nat.cast_zero]
        exact add_nonneg (div_nonneg (mul_nonneg (cal.positive _).le (by positivity)) (by norm_num)) (Nat.cast_nonneg _))
      exact ⟨_,_,a,f,v,g,prev,rank,host.down,rfl,rfl⟩
    · rintro n large δ small G H _ _ ⟨a,f,v,g,prev,old,oldDown,rfl,rfl⟩ shrinks host keep down live
      have below_eq (S : Physical q n) (sz:S.card≤k) : assignRank k G a v S=a S := ite_eq_right (by omega)
      obtain ⟨a',f',now,unchanged⟩ := lower.repair ((le_max_left ..).trans large) (small.trans (min_le_left ..))
        G H a f prev shrinks host keep down (fun j small S hs kept=>by
          simpa only [below_eq S ((mem_partite.mp hs).1.le.trans small)] using live j (by omega) S hs kept)
      let seed := (otherSites k H).filter (·∈keep)
      have wasBad (S) (hs:S∈seed) : S∈otherSites k G := by
        obtain ⟨top,kept⟩ := mem_filter.mp hs
        obtain ⟨rank,notGood⟩ := mem_filter.mp top
        refine mem_filter.mpr ⟨rank,fun wasGood=>notGood (live (k+1) le_rfl S rank kept S ?_)⟩
        simp [assignRank,(mem_partite.mp rank).1,wasGood,delta_support]
      have stillOk (S) (hs:S∈seed) : LocalRecord a' S H k w (v S) (g S) := by
        have oldBad := wasBad S hs
        obtain ⟨rank,bad⟩ := mem_filter.mp oldBad
        have kept := (mem_filter.mp hs).2
        refine (old.rows S oldBad).rebase rank (fun T sub small=>?_) ?_
        · have ht : T∈partite q n T.card := mem_partite.mpr ⟨rfl,card_image_of_injOn ((physical_typed rank).2.mono sub)⟩
          exact (unchanged T.card small T ht (down S kept T sub)).1
        · simpa only [assignRank,ite_eq_left (mem_partite.mp rank).1,ite_eq_right bad] using live (k+1) le_rfl S rank kept
      obtain ⟨v',g',rank,same⟩ := fill ((le_max_right ..).trans large) (small.trans (min_le_right ..)) H host a' f' now seed
        (filter_subset ..) v g stillOk (fun T small=>
          (Nat.cast_le.mpr (variableDegree_mono univ (k+1) (fun _ hs=>wasBad _ hs) (fun S=>v S) g T)).trans (old.budget T small))
      refine ⟨_,_,⟨a',f',v',g',now,rank,host.down,rfl,rfl⟩,?_⟩
      intro j sz S hs kept
      obtain less|eq := lt_or_eq_of_le sz
      · have small : S.card≠k+1 := by rw [(mem_partite.mp hs).1];omega
        simpa only [assignRank,assignFresh,ite_eq_right small] using unchanged j (by omega) S hs kept
      subst j
      have size := (mem_partite.mp hs).1
      by_cases inH : S∈H
      · simp [assignRank,assignFresh,size,inH,shrinks inH]
      · have inSeed : S∈seed := mem_filter.mpr ⟨mem_filter.mpr ⟨hs,inH⟩,kept⟩
        simpa only [assignRank,assignFresh,ite_eq_left size,ite_eq_right inH,ite_eq_right (mem_filter.mp (wasBad S inSeed)).2] using same S inSeed

/-- A record is retained when every lower-row support in its dependency set
avoids this batch of explicitly dropped physical sets. -/
def spared {q n} (h : ℕ) (P : RecordMap q n) (drops : Finset (Physical q n)) (S : Physical q n) : Prop :=
  ∀ T⊆S,T.card≤h → ∀b∈(P T).support,∀d∈drops,¬d⊆b

def afterDrops {q n} (G : Set (Physical q n)) (drops : Finset (Physical q n)) : Set (Physical q n) :=
  {S | S∈G ∧ ∀d∈drops,¬d⊆S}

theorem LowerService.repair_drops {q r h M n n₀ : ℕ} {K δ₀ δ : ℝ} (d : LowerService q r h M K δ₀ n₀)
    (large : n₀≤n) (small : δ≤δ₀) (G : Set (Physical q n)) (P : RecordMap q n) (F : Grounds q n)
    (saved : d.saved G P F) (drops : Finset (Physical q n)) (host : LowerHost q r n δ (afterDrops G drops)) :
    ∃P' F',d.saved (afterDrops G drops) P' F' ∧
      ∀j≤h,∀S∈partite q n j,spared h P drops S → P' S=P S ∧ F' S=F S := by
  apply d.repair large small G (afterDrops G drops) P F saved (fun _ hx=>hx.1) host {S | spared h P drops S}
  · intro S hs T sub R inside
    exact hs R (inside.trans sub)
  · intro j small S hs keep t ht
    exact ⟨(d.prior saved).live j small S hs t ht t Subset.rfl,keep S Subset.rfl ((mem_partite.mp hs).1.le.trans small) t ht⟩

end DesignThresholds.PartiteLift
