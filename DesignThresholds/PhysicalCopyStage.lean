module

public import DesignThresholds.OrdinaryCopies
public import DesignThresholds.OrdinaryTemplate

@[expose] public section

/-! Ordinary complete-host template and its sparse physical copy stage. -/
noncomputable section
namespace DesignThresholds.Template.TopPlacement
open Replacement Signed Filter

/-- The size and ordinary divisibility needed by the bounded rooted absorber.
The root size counts actual physical vertices. -/
theorem CopySystem.candidate {n q h w : ℕ} {X Y forbidden : Finset (Site n)} {good : Site n→Prop}
    {P : Site n→Weights (Fin n)} {J : Site n→Finset (Site n)} {row : Site n→Weights (Fin n)}
    {B : ℕ→ℝ} {ε : ℝ} (sys : CopySystem q h w X Y forbidden good P J row B ε)
    (t : Site n) (sz : t.card=q) (supported : t.powersetCard (h+1)⊆X∪Y) :
    let piece := (t.powersetCard (h+1)).biUnion J
    piece⊆ordinary n (h+1) ∧ piece.card≤q.choose (h+1)*w ∧
      (piece.biUnion id).card≤(q.choose (h+1)*w)*(h+1) ∧
      Robust.OrdinaryDivisible q (h+1) n (fun R => if R∈piece then 1 else 0) := by
  classical
  let piece := (t.powersetCard (h+1)).biUnion J
  have rank (R) (hr:R∈piece) : R.card=h+1 := by
    obtain ⟨S,hs,mem⟩ := Finset.mem_biUnion.mp hr
    exact (sys.allowed S (supported hs) R mem).1
  have bound : piece.card≤q.choose (h+1)*w := (Finset.card_biUnion_le ..).trans
    (calc
      ∑ S∈t.powersetCard (h+1), (J S).card ≤ ∑ _S∈t.powersetCard (h+1), w :=
        Finset.sum_le_sum (fun S hs => sys.bounded S (supported hs))
      _ = _ := by simp [Finset.card_powersetCard,sz])
  refine ⟨fun _ hr => mem_ordinary.mpr (rank _ hr),bound,
    (Finset.card_biUnion_le ..).trans ((Finset.sum_const_nat rank).le.trans (Nat.mul_le_mul_right _ bound)),?_⟩
  intro i small I hi
  have ic := mem_ordinary.mp hi
  have dvd := sys.piece_divisible t sz supported I (Finset.subset_univ _) (ic ▸ small)
  rw [ic] at dvd
  exact_mod_cast (show (((q-i).choose (h+1-i):ℕ):ℤ) ∣
    ((∑ R∈star (ordinary n (h+1)) I, (if R∈piece then 1 else 0 : ℕ)):ℤ) by
      simpa only [project,Copies.indicator,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using! dvd)

/-- With τ=ε, one abstract template, one lower-rank hierarchy and one
simple physical copy system coexist for every allowed input X. The additional
forbidden ridge coefficient may be fixed after every degree ceiling. -/
theorem sparse_ordinary_copy_stage (q h : ℕ) (rq : h+1<q) :
    ∃ b w : ℕ, 1≤b ∧ ∃ B : ℕ→ℝ, (∀ j, 0<B j) ∧ ∃ δ₀ : ℝ, 0<δ₀ ∧
    ∀ F : ℝ, 0≤F → ∃ ε₀ : ℝ, 0<ε₀ ∧ ∀ ε : ℝ, 0<ε → ε≤ε₀ →
    ∀ᶠ n : ℕ in atTop, ∀ (good : Site n→Prop) [DecidablePred good], good ∅ →
    (∀ S, good S → ∀ C⊆S, good C) → ∀ δ : ℝ, δ≤δ₀ →
    (∀ C : Site n, C.card<h → good C →
      ((Finset.univ.filter (fun x => x∉C ∧ ¬good (insert x C))).card:ℝ)≤δ*n) →
    ∀ X forbidden : Finset (Site n), X⊆ordinary n (h+1) → Disjoint X forbidden →
    (∀ S∈X, ∀ C⊆S, C.card≤h → good C) →
    (∀ C : Site n, C.card=h → (degree X C:ℝ)≤ε*n) →
    (∀ C : Site n, C.card=h → good C → (degree forbidden C:ℝ)≤(δ+F*ε)*n) →
    ∃ (Y blocks : Finset (Site n)) (P row : Site n→Weights (Fin n)) (J : Site n→Finset (Site n)),
      AbstractOrdinary q (h+1) b X Y blocks ∧
      (∀ C : Site n, C.card=h → (degree Y C:ℝ)≤b*ε*n ∧ (degree blocks C:ℝ)≤((b:ℝ)+1)*b*ε*n) ∧
      CopySystem q h w X Y forbidden good P J row B ε := by
  obtain ⟨b,hb,δA,ad,abstract⟩ := ordinary_abstract_template q (h+1) (by omega) rq
  obtain ⟨M,_,K,hK,δL,ld,nL,hierarchy⟩ := physical_hierarchy h
  obtain ⟨w,B,hB,δC,cd,nC,copies⟩ := ordinary_top_copies q h M rq.le K b 1 hK.le (Nat.cast_nonneg _) zero_le_one
  refine ⟨b,w,hb,B,hB,min δL δC,lt_min ld cd,?_⟩
  intro F hF
  obtain ⟨εC,ep,top⟩ := copies F hF
  refine ⟨min δA εC,lt_min ad ep,?_⟩
  intro ε hε εsmall
  obtain ⟨N,hN⟩ := exists_nat_ge (1/ε)
  filter_upwards [abstract ε hε (εsmall.trans (min_le_left ..)),eventually_ge_atTop nL,eventually_ge_atTop nC,eventually_ge_atTop N]
    with n dp largeL largeC largeN
  intro good _ empty down δ hδ missing X forbidden rank dis legal ridge avoid
  obtain ⟨Y,blocks,abs,ridges,allRidges⟩ := dp X rank (fun C sc => ridge C (by omega))
  obtain ⟨P,W,lower⟩ := hierarchy n largeL good empty down δ (hδ.trans (min_le_left ..)) missing
  have scale : 1≤ε*n := by
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp (hN.trans (by exact_mod_cast largeN))
  obtain ⟨J,row,sys⟩ := top n largeC δ ε (hδ.trans (min_le_right ..)) hε (εsmall.trans (min_le_right ..)) scale
    X Y forbidden rank abs.uniform abs.disjoint dis (fun C hc => by simpa using ridge C hc)
    (fun C hc => ridges C (by omega)) good missing avoid legal P W lower
  exact ⟨Y,blocks,P,row,J,abs,fun C hc => ⟨ridges C (by omega),(allRidges C (by omega)).2⟩,sys⟩

end DesignThresholds.Template.TopPlacement
