module

public import DesignThresholds.PhysicalLevel

@[expose] public section

/-! Physical signed projection records at every ordinary rank below the top rank. -/
noncomputable section
namespace DesignThresholds.Template.Signed
open Replacement

/-- A single system of physical arrays and private labels. Every projection
uses the same previously placed rows, even when their physical vertices overlap. -/
structure PhysicalHierarchy (n h M : ℕ) (K : ℝ) (good : Finset (Fin n)→Prop)
    (P : Finset (Fin n)→Weights (Fin n)) (W : Finset (Fin n)→Finset (Fin n)) : Prop where
  identity : ∀ S, S.card≤h → good S → P S=unitRow S
  mass_le : ∀ S, S.card≤h → mass Finset.univ S.card (P S)≤M
  projection : ∀ S, S.card≤h → ∀ I : Finset (Fin n), I.card<S.card →
    project Finset.univ S.card (P S) I=subfaceSum P S I.card I
  valid : ∀ S, S.card≤h → ∀ B, P S B≠0 → B.card=S.card ∧ ∀ C⊆B, good C
  fresh : ∀ S, S.card≤h → ¬good S →
    Disjoint (boundaryGround Finset.univ (S.card-1) S P) (W S)
  parent : ∀ S, S.card≤h → ¬good S → ∀ B, P S B≠0 →
    (B∩W S).Nonempty ∧ ∃ T∈S.powersetCard (S.card-1), ∃ I∈ordinary n (S.card-1),
      P T I≠0 ∧ B \ W S⊆I
  degrees : ∀ j≤h, ∀ C : Finset (Fin n), C.card≤j →
    (∑ S∈ordinary n j, (signedDegree Finset.univ j (P S) C:ℝ)) ≤ K*(n:ℝ)^(j-C.card)

theorem empty_hierarchy (n : ℕ) (good : Finset (Fin n)→Prop) (base : good ∅) :
    PhysicalHierarchy n 0 1 1 good unitRow (fun _ => ∅) := by
  classical
  constructor
  · intros; rfl
  · intro S sz
    have eq := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero sz)
    simp [eq,mass,unitRow]
  · intro S sz I lt
    omega
  · intro S sz B nz
    have eq := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero sz)
    have bs : B=S := by_contra (fun ne => nz (ite_eq_right ne))
    subst S
    subst B
    simpa using base
  · intros; exact Finset.disjoint_empty_right _
  · intro S sz no
    exact (no (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero sz) ▸ base)).elim
  · intro j hj C sz
    have jz := Nat.eq_zero_of_le_zero hj
    have cz := Finset.card_eq_zero.mp (by omega : C.card=0)
    simp [jz,cz,ordinary,signedDegree,star,unitRow]

def setLevel {n : ℕ} {Z : Type*} (j : ℕ) (atRank rest : Finset (Fin n) → Z) (S : Finset (Fin n)) : Z :=
  if S.card=j then atRank S else rest S

private theorem subface_prior {n k j : ℕ} (v P : Finset (Fin n)→Weights (Fin n))
    (S : Finset (Fin n)) (small : j<k+1) :
    subfaceSum (setLevel (k+1) v P) S j=subfaceSum P S j := by
  funext I
  apply Finset.sum_congr rfl
  intro T hT
  have eq := (Finset.mem_powersetCard.mp hT).2
  simp [setLevel,show T.card≠k+1 by omega]

private theorem ground_prior {n k j : ℕ} (v P : Finset (Fin n)→Weights (Fin n))
    (S : Finset (Fin n)) (small : j<k+1) :
    boundaryGround Finset.univ j S (setLevel (k+1) v P)=boundaryGround Finset.univ j S P := by
  unfold boundaryGround
  rw [subface_prior v P S small]

theorem extend_hierarchy {n k M L : ℕ} {K : ℝ} {good : Finset (Fin n)→Prop} [DecidablePred good]
    (P : Finset (Fin n)→Weights (Fin n)) (W : Finset (Fin n)→Finset (Fin n))
    (previous : PhysicalHierarchy n k M K good P W)
    (B : ℕ→ℝ) (hB : ∀ j, 0≤B j)
    (v : Finset (Fin n)→Weights (Fin n)) (F : Finset (Fin n)→Finset (Fin n))
    (rank : PhysicalRank n k L B P ((ordinary n (k+1)).filter good)
        ((ordinary n (k+1)).filter (fun S => ¬good S)) good v F) :
    PhysicalHierarchy n (k+1) (max M L) (max K (∑ j∈Finset.range (k+2), B j)) good
      (setLevel (k+1) v P) (setLevel (k+1) F W) := by
  classical
  have bound (C : Finset (Fin n)) (sz : C.card≤k+1) : B C.card≤∑ j∈Finset.range (k+2), B j :=
    Finset.single_le_sum (fun j _ => hB j) (Finset.mem_range.mpr (by omega))
  have span : (ordinary n (k+1)).filter good ∪ (ordinary n (k+1)).filter (fun S => ¬good S) = ordinary n (k+1) :=
    Finset.filter_union_filter_not_eq ..
  constructor
  · intro S small gs
    by_cases eq : S.card=k+1
    · simpa only [setLevel,ite_eq_left eq] using rank.identity S (Finset.mem_filter.mpr ⟨mem_ordinary.mpr eq,gs⟩)
    · simpa only [setLevel,ite_eq_right eq] using previous.identity S (by omega) gs
  · intro S small
    by_cases eq : S.card=k+1
    · simpa only [setLevel,ite_true,eq] using (rank.mass_le S).trans (le_max_right M _)
    · simpa only [setLevel,ite_eq_right eq] using (previous.mass_le S (by omega)).trans (le_max_left _ L)
  · intro S small I lt
    rw [subface_prior v P S (by omega)]
    by_cases eq : S.card=k+1
    · simpa only [setLevel,ite_true,eq] using rank.projections S (by rw [span]; exact mem_ordinary.mpr eq) I (by omega)
    · simpa only [setLevel,ite_eq_right eq] using previous.projection S (by omega) I lt
  · intro S small R nz
    by_cases eq : S.card=k+1
    · rw [setLevel,ite_eq_left eq] at nz
      simpa only [eq] using rank.good_support S R nz
    · rw [setLevel,ite_eq_right eq] at nz
      exact previous.valid S (by omega) R nz
  · intro S small neg
    rw [ground_prior v P S (by omega)]
    by_cases eq : S.card=k+1
    · have current :=  rank.generated S (Finset.mem_filter.mpr ⟨mem_ordinary.mpr eq,neg⟩)
      simpa only [setLevel,ite_true,eq,Nat.add_sub_cancel] using current.disjoint
    · simpa only [setLevel,ite_eq_right eq] using previous.fresh S (by omega) neg
  · intro S small neg R nz
    by_cases eq : S.card=k+1
    · rw [setLevel,ite_eq_left eq] at nz ⊢
      rw [eq,Nat.add_sub_cancel]
      have current :=  rank.generated S (Finset.mem_filter.mpr ⟨mem_ordinary.mpr eq,neg⟩)
      obtain ⟨_,fr,⟨T,ht,I,hi,nonzero,olds⟩,_⟩ := current.support R nz
      have st := (Finset.mem_powersetCard.mp ht).2
      exact ⟨fr,T,ht,I,hi,by simpa only [setLevel,ite_eq_right (by omega : T.card≠k+1)] using nonzero,olds⟩
    · rw [setLevel,ite_eq_right eq] at nz ⊢
      obtain ⟨meets,T,ht,I,hi,nonzero,inc⟩ := previous.parent S (by omega) neg R nz
      have st := (Finset.mem_powersetCard.mp ht).2
      exact ⟨meets,T,ht,I,hi,by simpa only [setLevel,ite_eq_right (by omega : T.card≠k+1)] using nonzero,inc⟩
  · intro j hj C small
    by_cases eq : j=k+1
    · subst j
      have same (S) (hs : S∈ordinary n (k+1)) : setLevel (k+1) v P S=v S := ite_eq_left (mem_ordinary.mp hs)
      have sumEq := Finset.sum_congr (s₁ := ordinary n (k+1)) rfl (fun S hs => congrArg
        (fun row : Weights (Fin n) => (signedDegree Finset.univ (k+1) row C:ℝ)) (same S hs))
      rw [sumEq]
      exact (rank.degrees C small).trans (mul_le_mul_of_nonneg_right
        ((bound C small).trans (le_max_right ..)) (pow_nonneg (Nat.cast_nonneg _) _))
    · have same (S) (hs : S∈ordinary n j) : setLevel (k+1) v P S=P S :=
        ite_eq_right ((mem_ordinary.mp hs).trans_ne eq)
      have sumEq := Finset.sum_congr (s₁ := ordinary n j) rfl (fun S hs => congrArg
        (fun row : Weights (Fin n) => (signedDegree Finset.univ j row C:ℝ)) (same S hs))
      rw [sumEq]
      exact (previous.degrees j (by omega) C small).trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg (Nat.cast_nonneg _) _))

/-- The ordinary physical construction at every rank through h. For §4 take
h=r−1. Constants are chosen before the host order and the downward-closed
good family. All good abstract faces carry their exact physical unit masses. -/
theorem physical_hierarchy (h : ℕ) :
    ∃ M : ℕ, 1≤M ∧ ∃ K : ℝ, 0<K ∧ ∃ δ₀ : ℝ, 0<δ₀ ∧ ∃ n₀ : ℕ,
    ∀ n≥n₀, ∀ (good : Finset (Fin n)→Prop) [DecidablePred good],
    good ∅ → (∀ S, good S → ∀ C⊆S, good C) → ∀ δ : ℝ, δ≤δ₀ →
    (∀ C : Finset (Fin n), C.card<h → good C →
      ((Finset.univ.filter (fun x => x∉C ∧ ¬good (insert x C))).card:ℝ) ≤ δ*n) →
      ∃ P W, PhysicalHierarchy n h M K good P W := by
  induction h with
  | zero =>
    refine ⟨1,le_refl _,1,zero_lt_one,1,zero_lt_one,0,?_⟩
    intro n _ good _ base _ _ _ _
    exact ⟨_,_,empty_hierarchy n good base⟩
  | succ k ih =>
    obtain ⟨M,hM,K,hK,δold,hδold,nold,oldBuild⟩ := ih
    obtain ⟨L,_,cap,hcap,δnew,hδnew,nnew,level⟩ := uniform_physical_level k M K hK.le
    refine ⟨max M L,hM.trans (le_max_left ..),max K (∑ j∈Finset.range (k+2), cap j),
      hK.trans_le (le_max_left ..),min δold δnew,lt_min hδold hδnew,max nold nnew,?_⟩
    intro n hn good _ base down δ hδ extension
    obtain ⟨P,W,old⟩ := oldBuild n ((le_max_left ..).trans hn) good base down δ
      (hδ.trans (min_le_left ..)) (fun C sz => extension C (by omega))
    let fixed := (ordinary n (k+1)).filter good
    let sites := (ordinary n (k+1)).filter (fun S => ¬good S)
    have separate : Disjoint fixed sites := Finset.disjoint_left.mpr
      (fun _ a b => (Finset.mem_filter.mp b).2 (Finset.mem_filter.mp a).2)
    obtain ⟨v,F,generated⟩ := level n ((le_max_right ..).trans hn) fixed sites
      (Finset.filter_subset ..) (Finset.filter_subset ..) separate good δ (hδ.trans (min_le_right ..))
      extension P (fun T ht => by
        have eq := mem_ordinary.mp ht
        simpa only [eq] using old.mass_le T eq.le)
      (fun T ht I lt => by
        have eq := mem_ordinary.mp ht
        simpa only [eq] using old.projection T eq.le I (lt.trans_eq eq.symm))
      (fun T ht I _ nz => (old.valid T (mem_ordinary.mp ht).le I nz).2)
      (fun S hs => down S (Finset.mem_filter.mp hs).2)
      (fun S hs T sub => by
        have sz := mem_ordinary.mp (Finset.mem_filter.mp hs).1
        have small := Finset.card_lt_card sub
        exact old.identity T (by omega) (down S (Finset.mem_filter.mp hs).2 T sub.1))
      (old.degrees k (le_refl _))
    exact ⟨_,_,extend_hierarchy P W old cap (fun j => (hcap j).le) v F generated⟩

end DesignThresholds.Template.Signed
