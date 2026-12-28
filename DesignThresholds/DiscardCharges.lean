module

public import DesignThresholds.PlacedStates

@[expose] public section

/-! Direct and inherited discards in an ordinary template. Discards below the
top rank are indexed by the actual nonzero physical rows of the current signed
hierarchy. A hit on a copy or an extra face is charged to its active state. -/
noncomputable section
namespace DesignThresholds.Template.TopPlacement
open Signed Replacement Shared RefinedAbsorption Finset

def lowerHits {n : ℕ} (P : Site n → Weights (Fin n)) (k : ℕ) (C : Site n) :=
  (ordinary n k).filter (fun S => 0<signedDegree univ k (P S) C)

theorem mem_lowerHits {n k : ℕ} {P : Site n → Weights (Fin n)} {C S : Site n} :
    S ∈ lowerHits P k C ↔ S.card=k ∧ ∃ t : Site n, t.card=k ∧ P S t≠0 ∧ C⊆t := by
  rw [lowerHits,mem_filter,mem_ordinary,signedDegree]
  constructor
  · rintro ⟨sz,pos⟩
    obtain ⟨t,ht,hp⟩ := (sum_pos_iff_of_nonneg (fun t _ => Nat.zero_le ((P S t).natAbs))).mp pos
    obtain ⟨rt,sub⟩ := mem_filter.mp ht
    exact ⟨sz,t,(mem_powersetCard.mp rt).2,Int.natAbs_pos.mp hp,sub⟩
  · rintro ⟨sz,t,rt,nz,sub⟩
    exact ⟨sz,(Int.natAbs_pos.mpr nz).trans_le (single_le_sum (f:=fun t => (P S t).natAbs)
      (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,rt⟩,sub⟩))⟩

def affectedLower {n : ℕ} (P : Site n → Weights (Fin n)) (h : ℕ) (blocks : Finset (Site n)) (C : Site n) :=
  (range (h+1)).biUnion (fun k => (lowerHits P k C).biUnion (star blocks))

/-- Every candidate reachable from a directly hit row by proper-subset
dependencies is counted by the single incidence test on its abstract block. -/
theorem mem_affectedLower {n h : ℕ} {P : Site n → Weights (Fin n)} {blocks : Finset (Site n)} {C t : Site n} :
    t ∈ affectedLower P h blocks C ↔ t∈blocks ∧
      ∃ S⊆t, S.card≤h ∧ ∃ z : Site n, z.card=S.card ∧ P S z≠0 ∧ C⊆z := by
  constructor
  · intro ht
    obtain ⟨k,hk,inlevel⟩ := mem_biUnion.mp ht
    obtain ⟨S,hs,st⟩ := mem_biUnion.mp inlevel
    obtain ⟨sz,z,rz,nz,cz⟩ := mem_lowerHits.mp hs
    obtain ⟨tb,sub⟩ := mem_filter.mp st
    exact ⟨tb,S,sub,sz ▸ Nat.le_of_lt_succ (mem_range.mp hk),z,rz.trans sz.symm,nz,cz⟩
  · rintro ⟨tb,S,sub,sz,z,rz,nz,cz⟩
    exact mem_biUnion.mpr ⟨S.card,mem_range.mpr (by omega),mem_biUnion.mpr ⟨S,
      mem_lowerHits.mpr ⟨rfl,z,rz,nz,cz⟩,mem_filter.mpr ⟨tb,sub⟩⟩⟩

theorem affectedLower_cost {q h n M : ℕ} {K R ε : ℝ} (hK : 0≤K) (hR : 0≤R) (hε : 0≤ε)
    (rq : h≤q) {good : Site n→Prop} {P : Site n → Weights (Fin n)} {W : Site n → Site n}
    (hier : PhysicalHierarchy n h M K good P W) (blocks : Finset (Site n)) (rank : blocks⊆ordinary n q)
    (ridge : ∀ S : Site n, S.card=h → (degree blocks S:ℝ)≤R*ε*n) (C : Site n) :
    ((affectedLower P h blocks C).card:ℝ) ≤ (h+1:ℕ)*K*R*ε*(n:ℝ)^(h+1-C.card) := by
  classical
  have level (k) (hk : k∈range (h+1)) :
      (((lowerHits P k C).biUnion (star blocks)).card:ℝ) ≤ K*(R*ε)*(n:ℝ)^(h+1-C.card) := by
    have kh := Nat.le_of_lt_succ (mem_range.mp hk)
    by_cases small : C.card≤k
    · have hitBound : ((lowerHits P k C).card:ℝ)≤K*(n:ℝ)^(k-C.card) := by
        have cnt : (lowerHits P k C).card ≤ ∑ S∈ordinary n k, signedDegree univ k (P S) C := by
          calc
            _ = ∑ _S∈lowerHits P k C, 1 := by simp
            _ ≤ ∑ S∈lowerHits P k C, signedDegree univ k (P S) C := sum_le_sum (fun S hs => (mem_filter.mp hs).2)
            _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => Nat.zero_le _)
        have realBound := Nat.cast_le (α:=ℝ).mpr cnt
        rw [Nat.cast_sum] at realBound
        exact realBound.trans (hier.degrees k kh C small)
      have cost := lower_record_cost (lowerHits P k C) blocks id id (fun _ _ => False)
        (fun _ _ hf => hf.elim) ((lowerHits P k C).biUnion (star blocks))
        (fun t ht => by
          obtain ⟨S,hs,st⟩ := mem_biUnion.mp ht
          exact ⟨(mem_filter.mp st).1,S,hs,S,Relation.ReflTransGen.refl,(mem_filter.mp st).2⟩)
        small kh (Nat.cast_nonneg n) (mul_nonneg hR hε) (a:=1) (by simp)
        (fun S hs => (mem_lowerHits.mp hs).1) (fun t ht => rq.trans_eq (mem_ordinary.mp (rank ht)).symm)
        hitBound ridge
      simpa only [one_pow,mul_one] using cost
    · have em : lowerHits P k C = ∅ := eq_empty_iff_forall_notMem.mpr fun S hs => by
        obtain ⟨_,t,rt,_,ct⟩ := mem_lowerHits.mp hs
        exact small ((card_le_card ct).trans_eq rt)
      simp only [em,biUnion_empty,card_empty,Nat.cast_zero]
      positivity
  have bound := Nat.cast_le (α:=ℝ).mpr (card_biUnion_le (s:=range (h+1)) (t:=fun k => (lowerHits P k C).biUnion (star blocks)))
  rw [Nat.cast_sum] at bound
  refine (bound.trans (sum_le_sum level)).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  ring

def affectedTop {n : ℕ} (used : Finset (Site n)) (rootExtra : Site n→Finset (Site n)) (C : Site n) :=
  used.filter (fun t => (star (rootExtra t) C).Nonempty)

/-- A hit anywhere in a candidate's root copies or its extra faces has a
witnessing issued block in its active state. Counting those physical occurrences
bounds all directly discarded absorber records at once, including retirements. -/
theorem affectedTop_cost {q r n : ℕ} (used : Finset (Site n)) (rootExtra on off : Site n→Finset (Site n))
    (tickets : Finset (Ticket n)) (dec : ∀ t∈used, IsDecomposition q r (rootExtra t) (on t))
    (mem : ∀ i b t, (i,b,t)∈tickets ↔ i∈used ∧ t∈(if b then on i else off i)) (C : Site n) :
    (affectedTop used rootExtra C).card ≤ (tickets.filter (fun t => C⊆t.2.2)).card := by
  classical
  let usedTickets := tickets.filter (fun t => C⊆t.2.2)
  suffices sub : affectedTop used rootExtra C ⊆ usedTickets.image Prod.fst from
    (card_le_card sub).trans card_image_le
  intro i hi
  obtain ⟨use,⟨f,hf⟩⟩ := mem_filter.mp hi
  obtain ⟨fi,cf⟩ := mem_filter.mp hf
  rw [←(decomp_matching (dec i use)).2] at fi
  obtain ⟨t,ht,ft⟩ := (mem_covered _).mp fi
  exact mem_image.mpr ⟨(i,true,t),mem_filter.mpr ⟨(mem ..).mpr ⟨use,ht⟩,cf.trans (mem_powersetCard.mp ft).1⟩,rfl⟩

end DesignThresholds.Template.TopPlacement
