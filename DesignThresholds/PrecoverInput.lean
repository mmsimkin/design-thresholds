module

public import DesignThresholds.PivotStage

@[expose] public section

/-! Exact ordinary precover input and the consequences of minimality. -/
noncomputable section
open scoped Classical
namespace DesignThresholds.Precover
open Finset

/-- Finite ordinary data of the precover lemma before exposure. -/
structure OrdinaryData (q r lam n : ℕ) (γ : ℝ) where
  O : Set (Finset (Fin n))
  D : Set (Finset (Fin n))
  initial : Finset (Fin n)→ℕ
  forbidden : Finset (Finset (Fin n))
  damaged : Finset (Finset (Fin n))
  protectedFaces : Finset (Finset (Fin n))
  marked : Finset (Finset (Fin n))
  host : Robust.Instance (ordinary n) {univ} q r lam n γ O initial forbidden
  divisible : Robust.OrdinaryDivisible q r n initial
  sub : D⊆O
  emptyD : ∅∈D
  downward : ∀ I∈D,∀ T⊆I,T∈D
  newHoles : ∀ C∈D, C.card+1<r →
    ((univ.filter (fun v => v∉C ∧ insert v C∈O ∧ insert v C∉D)).card:ℝ)≤γ^(r+1)*n
  damagedRank : damaged⊆ordinary n r
  cleanDamaged : ∀ E∈damaged,Robust.GoodFace D E
  sparseDamage : ∀ C : Finset (Fin n), C.card+1=r → (degree damaged C:ℝ)≤γ^(r+1)*n
  protectedRank : protectedFaces⊆ordinary n r
  cleanProtected : ∀ E∈protectedFaces,Robust.GoodFace D E
  sparseProtected : ∀ C : Finset (Fin n), C.card+1=r → (degree protectedFaces C:ℝ)≤γ*n
  separate : Disjoint damaged protectedFaces
  markedDamaged : marked⊆damaged
  positiveMarked : ∀ E∈marked,0< initial E

namespace OrdinaryData
variable {q r lam n : ℕ} {γ : ℝ} (D : OrdinaryData q r lam n γ)

def candidates := pivots D.O D.D D.damaged

def special := D.marked∪D.protectedFaces

theorem height {T} (good : T∈D.D) : T.card<r := (D.host.legal T (D.sub good)).1

theorem pivot_rank {S} (pivot : S∈D.candidates) : S.card≤r := by
  rcases mem_union.mp pivot with p|p
  · exact (D.host.legal S (mem_filter.mp p).2.1).1.le
  · exact (mem_ordinary.mp (D.damagedRank p)).le

theorem pivot_nonempty (hr : 1≤r) {S} (pivot : S∈D.candidates) : 1≤S.card := by
  rcases mem_union.mp pivot with p|p
  · apply Nat.one_le_iff_ne_zero.mpr
    exact fun h => (mem_filter.mp p).2.2.1 ((card_eq_zero.mp h).symm ▸ D.emptyD)
  · rw [mem_ordinary.mp (D.damagedRank p)];exact hr

theorem antichain {S T} (s : S∈D.candidates) (t : T∈D.candidates) (sub : S⊆T) : S=T :=
  pivot_antichain (fun _ h => D.height h) D.damagedRank D.cleanDamaged s t sub

theorem member_clean {past : Finset (Finset (Fin n))} (pr : past⊆D.candidates) {S}
    (pivot : S∈D.candidates) (fresh : S∉past) : Clean D.O r past S :=
  clean_pivot D.sub (fun _ h => D.height h) D.damagedRank D.cleanDamaged pivot pr fresh

theorem past_ridge (hg : 0≤γ) {past : Finset (Finset (Fin n))} (pr : past⊆D.candidates) (C) :
    (degree (past.filter (fun P => P.card=C.card+1)) C:ℝ)≤γ^(r+1)*n :=
  (Nat.cast_le.mpr (degree_mono (filter_subset_filter _ pr) C)).trans
    (pivot_ridge (pow_nonneg hg _) (fun Z h => (D.host.legal Z h).1)
      D.damagedRank D.newHoles D.sparseDamage C)

theorem special_rank : D.special⊆ordinary n r := union_subset (D.markedDamaged.trans D.damagedRank) D.protectedRank

theorem special_ridge (hg : 0≤γ) (unit : γ≤1) (C : Finset (Fin n)) (sr : C.card+1=r) :
    (degree D.special C:ℝ)≤2*γ*n := by
  have eq : degree D.special C ≤ degree D.marked C+degree D.protectedFaces C := by
    unfold degree special
    rw [filter_union]; exact card_union_le ..
  have eta : γ^(r+1)≤γ := by simpa using pow_le_pow_of_le_one hg unit (by omega : 1≤r+1)
  have a := (Nat.cast_le.mpr (degree_mono D.markedDamaged C)).trans
    ((D.sparseDamage C sr).trans (mul_le_mul_of_nonneg_right eta (Nat.cast_nonneg _)))
  have cb := Nat.cast_le (α:=ℝ).mpr eq
  rw [Nat.cast_add] at cb
  linarith only [cb,a,D.sparseProtected C sr]

theorem avoids_good {T} (good : T∈D.D) {P} (proc : P∈D.candidates) : ¬P⊆T := by
  intro sub
  have live := D.downward T good P sub
  rcases mem_union.mp proc with lo|hi
  · exact (mem_filter.mp lo).2.2.1 live
  · exact (D.height live).ne (mem_ordinary.mp (D.damagedRank hi))

theorem avoids_protected {E} (safe : E∈D.protectedFaces) {P} (pivot : P∈D.candidates) : ¬P⊆E := by
  intro sub
  rcases mem_union.mp pivot with lo|hi
  · have lt := (D.host.legal P (mem_filter.mp lo).2.1).1
    have ne : P≠E := by intro eq; rw [eq,mem_ordinary.mp (D.protectedRank safe)] at lt; omega
    exact (mem_filter.mp lo).2.2.1 (D.cleanProtected E safe P (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩))
  · have eq := eq_of_subset_of_card_le sub ((mem_ordinary.mp (D.protectedRank safe)).trans
      (mem_ordinary.mp (D.damagedRank hi)).symm).le
    exact disjoint_left.mp D.separate hi (eq ▸ safe)

theorem good_clean {T} (good : T∈D.D) {past : Finset (Finset (Fin n))} (pr : past⊆D.candidates) :
    Clean D.O r past T :=
  ⟨fun I sub _ => D.sub (D.downward T good I sub),fun _ hP => D.avoids_good good (pr hP)⟩

theorem finished_support {e} (er : e.card=r) (clean : Clean D.O r D.candidates e) :
    Robust.GoodFace D.D e ∧ e∉D.damaged := by
  refine ⟨?_,fun h => clean.2 e (mem_union_right _ h) Subset.rfl⟩
  intro T ht
  by_contra miss
  obtain ⟨P,part,no,good⟩ := Cascade.minimal_hole D.D miss
  have inside := part.trans ht.subset
  have rank := (card_le_card part).trans_lt ((card_lt_card ht).trans_eq er)
  have pivot : P∈D.candidates := mem_union_left _ (mem_filter.mpr ⟨mem_univ _,
    clean.1 P inside rank,no,good⟩)
  exact clean.2 P pivot inside

end OrdinaryData
end DesignThresholds.Precover
