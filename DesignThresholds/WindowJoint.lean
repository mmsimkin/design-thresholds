module

public import DesignThresholds.WindowStars

@[expose] public section

/-! Shared extensions are omitted only while testing the private stars.
Requiring all shared blocks to be absent gives the matching lower bound. -/
noncomputable section
namespace DesignThresholds.Process
open Finset Bernoulli
open scoped Classical
variable {E I : Type} [DecidableEq E] [DecidableEq I]

theorem binomialSmall_mono {m n : ℕ} (mn : m≤n) (l : ℕ) {p : ℝ} (pn : 0≤p) (p1 : p≤1) :
    binomialSmall n l p ≤ binomialSmall m l p := by
  have bound := prob_mono_universe (range_mono mn) pn p1 (event:=fun H=>¬H.card<l)
    (fun H K sub h a=>h ((card_le_card sub).trans_lt a))
  rw [prob_not,prob_not,underfull_exact,underfull_exact,card_range,card_range] at bound
  linarith

theorem binomialSmall_nonneg (m l : ℕ) {p : ℝ} (pn : 0≤p) (p1 : p≤1) : 0≤binomialSmall m l p :=
  sum_nonneg fun _ _=>mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg pn _)) (pow_nonneg (sub_nonneg.mpr p1) _)

theorem joint_star_bounds (Q : Finset E) (G : Finset I) (S : I→Finset E) (l D C : ℕ)
    (full : ∀i∈G,S i⊆Q) (size : ∀i∈G,(S i).card=D)
    (co : ∀i∈G,∀j∈G,i≠j → (S i∩S j).card≤C) {p : ℝ} (pn : 0≤p) (p1 : p≤1) :
    (1-p)^(G.card*((G.card-1)*C))*(binomialSmall D l p)^G.card ≤
      prob Q p (fun H=>∀i∈G,(H∩S i).card<l) ∧
    prob Q p (fun H=>∀i∈G,(H∩S i).card<l) ≤
      (binomialSmall (D-(G.card-1)*C) l p)^G.card := by
  let A := privateStar S ∅ G
  let U := G.biUnion A
  let T := (G.biUnion S)\U
  have aS (i) : A i ⊆ S i := sdiff_subset
  have owned (i) (hi : i∈G) : A i⊆U := subset_biUnion_of_mem A hi
  have priv (i) (hi : i∈G) : D-(G.card-1)*C ≤ (A i).card := by
    simpa [A] using private_size S (∅ : Finset E) G (fun j hj=>(size j hj).ge) co i hi
  have pieces : U⊆Q := biUnion_subset.mpr fun i hi=>(aS i).trans (full i hi)
  have shared : T⊆Q := sdiff_subset.trans (biUnion_subset.mpr full)
  have miss (i) (hi : i∈G) : ((S i)\A i).card≤(G.card-1)*C := by
    rw [card_sdiff_of_subset (aS i),size i hi];have := priv i hi;omega
  have thin : T.card≤G.card*((G.card-1)*C) := by
    apply (card_le_card (t:=G.biUnion (fun i=>S i\A i)) ?_).trans
      (card_biUnion_le_card_mul _ _ _ miss)
    intro z hz
    obtain ⟨inside,out⟩ := mem_sdiff.mp hz
    obtain ⟨i,hi,iz⟩ := mem_biUnion.mp inside
    exact mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨iz,(fun h=>out (owned i hi h))⟩⟩
  let test (H : Finset E) := ∀i∈G,(H∩A i).card<l
  let orig (H : Finset E) := ∀i∈G,(H∩S i).card<l
  have pr : prob U p test = ∏i∈G,binomialSmall (A i).card l p := by
    have exactLaw := disjoint_local_law U G A owned (private_disjoint S ∅ G) p (fun _ H=>H.card<l)
    simpa only [underfull_exact] using exactLaw
  have res (H : Finset E) : test (H∩U) ↔ test H := by
    exact forall₂_congr fun i hi=>by rw [inter_assoc,inter_eq_right.mpr (owned i hi)]
  have pos := binomialSmall_nonneg D l pn p1
  constructor
  · have comp := binary_local_law shared pieces (disjoint_left.mpr (fun z hT hU=>(mem_sdiff.mp hT).2 hU)) p (fun H=>Disjoint H T) test
    have no := prob_avoid (Q:=T) p (B:=T) Subset.rfl
    rw [no,pr] at comp
    apply le_trans _ ((le_of_eq comp.symm).trans (prob_mono_event pn p1 ?_))
    · apply mul_le_mul (pow_le_pow_of_le_one (sub_nonneg.mpr p1) (by linarith only [pn]) thin)
        _ (pow_nonneg pos _) (pow_nonneg (sub_nonneg.mpr p1) _)
      rw [←prod_const]
      exact prod_le_prod₀ (fun i _=>pos) (fun i hi=>binomialSmall_mono
        ((card_le_card (aS i)).trans_eq (size i hi)) l pn p1)
    · intro H _ hit i hi
      apply lt_of_le_of_lt (card_le_card (t:=H∩A i) ?_) ((res H).mp hit.2 i hi)
      intro z hz
      obtain ⟨hh,sz⟩ := mem_inter.mp hz
      apply mem_inter.mpr ⟨hh,?_⟩
      by_contra out
      have znot : z∉U := by
        rintro zz
        obtain ⟨j,hj,zj⟩ := mem_biUnion.mp zz
        by_cases same : i=j
        · exact out (same ▸ zj)
        · exact (mem_sdiff.mp zj).2 (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_erase.mpr ⟨same,hi⟩,sz⟩))
      have zt : z∈T := mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,hi,sz⟩,znot⟩
      exact disjoint_left.mp hit.1 (mem_inter.mpr ⟨hh,zt⟩) zt
  · have bnd : prob Q p orig ≤ prob Q p (fun H=>test (H∩U)) := prob_mono_event pn p1
      (fun H _ h=>(res H).mpr fun i hi=>(card_le_card (inter_subset_inter (Subset.rfl) (aS i))).trans_lt (h i hi))
    rw [prob_inter _ _ pieces,pr] at bnd
    apply bnd.trans
    rw [←prod_const]
    exact prod_le_prod₀ (fun i _=>binomialSmall_nonneg _ _ pn p1) (fun i hi=>binomialSmall_mono (priv i hi) l pn p1)

end DesignThresholds.Process
