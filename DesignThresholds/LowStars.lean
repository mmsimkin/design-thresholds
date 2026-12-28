module

public import DesignThresholds.HittingTilt

@[expose] public section
/-! Disjoint residual stars after deleting pinned blocks and shared extensions. -/
noncomputable section
namespace DesignThresholds.Process
open Finset Bulk.Product
open scoped Classical
variable {E F : Type} [Fintype E] [DecidableEq E] [DecidableEq F]
variable {Ω : E→Type} [∀ i,Fintype (Ω i)]

def privateStar (star : F→Finset E) (J : Finset E) (G : Finset F) (f : F) :=
  star f \ (J ∪ (G.erase f).biUnion star)

omit [Fintype E] in
theorem private_disjoint (star : F→Finset E) (J : Finset E) (G : Finset F) :
    (G : Set F).PairwiseDisjoint (privateStar star J G) := by
  intro f hf g hg ne
  refine disjoint_left.mpr fun i fi gi => ?_
  exact (mem_sdiff.mp fi).2 (mem_union_right _ (mem_biUnion.mpr
    ⟨g,mem_erase.mpr ⟨ne.symm,hg⟩,(mem_sdiff.mp gi).1⟩))

omit [Fintype E] in
theorem private_size (star : F→Finset E) (J : Finset E) (G : Finset F) {D C : ℕ}
    (deg : ∀ f∈G,D≤(star f).card) (co : ∀ f∈G,∀ g∈G,f≠g → (star f∩star g).card≤C)
    (f : F) (here : f∈G) : D-J.card-(G.card-1)*C ≤ (privateStar star J G f).card := by
  let taken := J ∪ (G.erase f).biUnion star
  have sub : (star f)∩taken ⊆ J ∪ (G.erase f).biUnion (fun g=>star f∩star g) := by
    intro i hi
    obtain ⟨inF,used⟩ := mem_inter.mp hi
    rcases mem_union.mp used with j|copied
    · exact mem_union_left _ j
    · obtain ⟨g,hg,ig⟩ := mem_biUnion.mp copied
      exact mem_union_right _ (mem_biUnion.mpr ⟨g,hg,mem_inter.mpr ⟨inF,ig⟩⟩)
  have bound := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left
    (card_biUnion_le_card_mul _ _ C (fun g hg => co f here g (mem_erase.mp hg).2 (mem_erase.mp hg).1.symm)) _))
  rw [card_erase_of_mem here] at bound
  have split := card_sdiff_add_card_inter (star f) taken
  have low := deg f here
  change _ ≤ ((star f)\taken).card
  omega

omit [Fintype E] in
theorem private_free (star : F→Finset E) (J : Finset E) (G : Finset F) :
    Disjoint J (G.biUnion (privateStar star J G)) := by
  refine disjoint_left.mpr fun i ij hh => ?_
  obtain ⟨f,_,hi⟩ := mem_biUnion.mp hh
  exact (mem_sdiff.mp hi).2 (mem_union_left _ ij)

theorem cylinder_low_stars (L : Law Ω) (J : Finset E) (G : Finset F) (star : F→Finset E)
    (allow hit : ∀i,Finset (Ω i)) {p t z : ℝ} (negative : t≤0) (pn : 0≤p)
    (physical : ∀i,∑o∈hit i,L.p i o=p) {D C : ℕ} (degree : ∀ f∈G,D≤(star f).card)
    (codegree : ∀ f∈G,∀ g∈G,f≠g → (star f∩star g).card≤C) :
    prob L (fun x => cylinder J allow x ∧ ∀f∈G,((star f∩sampled hit x).card:ℝ)≤z) ≤
      cylinderMass L J allow * Real.exp ((Real.exp t-1)*((D-J.card-(G.card-1)*C:ℕ):ℝ)*p-t*z)^G.card := by
  let B := privateStar star J G
  let U := G.biUnion B
  let m := D-J.card-(G.card-1)*C
  have control x (low : ∀ f∈G,((star f∩sampled hit x).card:ℝ)≤z) :
      ((U∩sampled hit x).card:ℝ) ≤ G.card*z := by
    have inc : U∩sampled hit x ⊆ G.biUnion (fun f=>star f∩sampled hit x) := by
      intro i hi
      obtain ⟨f,hf,hiF⟩ := mem_biUnion.mp (mem_inter.mp hi).1
      exact mem_biUnion.mpr ⟨f,hf,mem_inter.mpr ⟨(mem_sdiff.mp hiF).1,(mem_inter.mp hi).2⟩⟩
    have bound := (card_le_card inc).trans card_biUnion_le
    calc _ ≤ ∑ f∈G,((star f∩sampled hit x).card:ℝ) := by exact_mod_cast bound
         _ ≤ _ := (sum_le_sum (fun f hf=>low f hf)).trans_eq (by simp)
  have pr := small_counts L J U (private_free star J G) allow hit negative _ control
  have size : G.card*m≤U.card := by
    change _≤(G.biUnion B).card
    rw [card_biUnion (private_disjoint star J G)]
    simpa using sum_le_sum (fun f hf => private_size star J G degree codegree f hf)
  have tn : Real.exp t-1≤0 := by linarith only [Real.exp_le_one_iff.mpr negative]
  apply pr.trans
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun _ _=>sum_nonneg (fun _ _=>L.nonneg ..)))
  rw [←Real.exp_natCast_mul,Real.exp_le_exp]
  simp only [physical,sum_const,nsmul_eq_mul]
  have scaled := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ).mpr size) pn
  push_cast at scaled
  dsimp only [m] at scaled
  nlinarith only [mul_le_mul_of_nonpos_left scaled tn]

end DesignThresholds.Process
