module

public import DesignThresholds.PartitePivotStage
public import DesignThresholds.PartitePivotBudget

@[expose] public section

/-! Exact partite precover input and the consequences of minimality. -/
noncomputable section
open scoped Classical
namespace DesignThresholds.Precover.Partite
open Finset Cascade

/-- Finite transversal data of the precover lemma before exposure. -/
structure Data (q r lam n : ℕ) (γ : ℝ) where
  O : Set (Row q n)
  D : Set (Row q n)
  initial : Row q n→ℕ
  forbidden : Finset (Row q n)
  damaged : Finset (Row q n)
  protectedFaces : Finset (Row q n)
  marked : Finset (Row q n)
  host : Robust.Instance (partite q n) (Robust.partClasses q n) q r lam n γ O initial forbidden
  balanced : Robust.Balanced q r n initial
  sub : D⊆O
  emptyD : ∅∈D
  downward : ∀ I∈D,∀ T⊆I,T∈D
  newHoles : ∀ C∈D, C.card+1<r →
    ∀ i : Fin q,(((Bulk.Partite.part n i).filter (fun v => v∉C ∧ insert v C∈O ∧ insert v C∉D)).card:ℝ)≤γ^(r+1)*n
  damagedRank : damaged⊆partite q n r
  cleanDamaged : ∀ E∈damaged,Robust.GoodFace D E
  sparseDamage : ∀ C : Row q n, C.card+1=r → (degree damaged C:ℝ)≤γ^(r+1)*n
  protectedRank : protectedFaces⊆partite q n r
  cleanProtected : ∀ E∈protectedFaces,Robust.GoodFace D E
  sparseProtected : ∀ C : Row q n, C.card+1=r → (degree protectedFaces C:ℝ)≤γ*n
  separate : Disjoint damaged protectedFaces
  markedDamaged : marked⊆damaged
  positiveMarked : ∀ E∈marked,0< initial E

namespace Data
variable {q r lam n : ℕ} {γ : ℝ} (D : Data q r lam n γ)

def low := univ.filter (fun S : Row q n => S∈D.O ∧ S∉D.D ∧ Robust.GoodFace D.D S)
def candidates := D.low∪D.damaged

def special := D.marked∪D.protectedFaces

theorem height {T} (good : T∈D.D) : T.card<r := (D.host.legal T (D.sub good)).1

theorem pivot_rank {S} (pivot : S∈D.candidates) : S.card≤r := by
  rcases mem_union.mp pivot with p|p
  · exact (D.host.legal S (mem_filter.mp p).2.1).1.le
  · exact ((mem_partite.mp (D.damagedRank p)).1).le

theorem pivot_nonempty (hr : 1≤r) {S} (pivot : S∈D.candidates) : 1≤S.card := by
  rcases mem_union.mp pivot with p|p
  · apply Nat.one_le_iff_ne_zero.mpr
    exact fun h => (mem_filter.mp p).2.2.1 ((card_eq_zero.mp h).symm ▸ D.emptyD)
  · rw [(mem_partite.mp (D.damagedRank p)).1];exact hr

theorem pivot_legal {S} (pivot : S∈D.candidates) : S∈partite q n S.card := by
  rcases mem_union.mp pivot with low|top
  · exact (D.host.legal S (mem_filter.mp low).2.1).2
  · have face := D.damagedRank top
    rwa [(mem_partite.mp face).1]

theorem pivot_proper {S} (pivot : S∈D.candidates) : Robust.GoodFace D.D S := by
  rcases mem_union.mp pivot with low|top
  · exact (mem_filter.mp low).2.2.2
  · exact D.cleanDamaged S top

theorem antichain {S T} (s : S∈D.candidates) (t : T∈D.candidates) (sub : S⊆T) : S=T := by
  by_contra ne
  have good := D.pivot_proper t S (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)
  rcases mem_union.mp s with lo|hi
  · exact (mem_filter.mp lo).2.2.1 good
  · exact (D.height good).ne (mem_partite.mp (D.damagedRank hi)).1

theorem member_clean {past : Finset (Row q n)} (sub : past⊆D.candidates) {S}
    (pivot : S∈D.candidates) (fresh : S∉past) :
    Survives (initialHoles (partite q n) D.O r ∪ past) S := by
  intro P hp inside
  rcases mem_union.mp hp with hole|early
  · have h := (mem_filter.mp hole).2
    by_cases eq : P=S
    · subst P
      rcases mem_union.mp pivot with lo|hi
      · exact h.2.2.1 (mem_filter.mp lo).2.1
      · exact h.1.ne (mem_partite.mp (D.damagedRank hi)).1
    · exact h.2.2.1 (D.sub (D.pivot_proper pivot P (Finset.ssubset_iff_subset_ne.mpr ⟨inside,eq⟩)))
  · exact fresh (D.antichain (sub early) pivot inside ▸ early)

private theorem low_load (gn : 0≤γ) (C : Row q n) :
    extensionLoad D.low C ≤ (q:ℝ)*(γ^(r+1)*n) := by
  let rows := D.low.filter (fun S=>S.card=C.card+1 ∧ C⊆S)
  by_cases any : rows.Nonempty
  · obtain ⟨S,hs⟩ := any
    obtain ⟨low,sz,inc⟩ := mem_filter.mp hs
    obtain ⟨good,_,proper⟩ := (mem_filter.mp low).2
    have cgood := proper C (Finset.ssubset_iff_subset_ne.mpr ⟨inc,by intro eq;rw [eq] at sz;omega⟩)
    let bad (i : Fin q) := (Bulk.Partite.part n i).filter (fun v=>v∉C ∧ insert v C∈D.O ∧ insert v C∉D.D)
    have cap := D.newHoles C cgood (sz ▸ (D.host.legal S good).1)
    have sub : rows ⊆ (univ.biUnion bad).image (fun v => insert v C) := by
      intro T ht
      obtain ⟨ht,size,inT⟩ := mem_filter.mp ht
      obtain ⟨old,out,_⟩ := (mem_filter.mp ht).2
      have single : (T \ C).card=1 := by rw [card_sdiff_of_subset inT,size];omega
      obtain ⟨v,eq⟩ := card_eq_one.mp single
      have new := (mem_sdiff.mp (eq ▸ mem_singleton_self v : v∈T\C)).2
      have name : insert v C=T := by simpa [eq,union_comm] using union_sdiff_of_subset inT
      exact mem_image.mpr ⟨v,mem_biUnion.mpr ⟨v.1,mem_univ _,mem_filter.mpr ⟨Bulk.Partite.mem_part.mpr rfl,new,name.symm ▸ old,name.symm ▸ out⟩⟩,name⟩
    have count := (card_le_card sub).trans (card_image_le.trans (card_biUnion_le (s:=univ) (t:=bad)))
    change (rows.card:ℝ)≤_
    calc _ ≤ (∑i : Fin q,((bad i).card:ℝ)) := by exact_mod_cast count
         _ ≤ ∑_i : Fin q, γ^(r+1)*n := sum_le_sum (fun i _=>cap i)
         _ = _ := by simp
  · change (rows.card:ℝ)≤_;rw [not_nonempty_iff_eq_empty.mp any,card_empty,Nat.cast_zero];positivity

theorem past_ridge (gn : 0≤γ) (qp : 1≤q) {past : Finset (Row q n)} (sub : past⊆D.candidates) (C : Row q n) :
    extensionLoad past C≤((q:ℝ)*γ^(r+1))*n := by
  let targets := past.filter (fun S=>S.card=C.card+1 ∧ C⊆S)
  by_cases top : C.card+1=r
  · have inject : targets⊆D.damaged.filter (C⊆·) := by
      intro S hs
      obtain ⟨mem,sz,inc⟩ := mem_filter.mp hs
      rcases mem_union.mp (sub mem) with lo|hurt
      · have lt := (D.host.legal S (mem_filter.mp lo).2.1).1;omega
      · exact mem_filter.mpr ⟨hurt,inc⟩
    have count := (Nat.cast_le (α:=ℝ).mpr (card_le_card inject)).trans (D.sparseDamage C top)
    apply count.trans
    exact (le_mul_of_one_le_left (by positivity) (by exact_mod_cast qp : (1:ℝ)≤q)).trans_eq (by ring)
  · have inject : targets⊆D.low.filter (fun S=>S.card=C.card+1 ∧ C⊆S) := by
      intro S hs
      obtain ⟨mem,sz,inc⟩ := mem_filter.mp hs
      rcases mem_union.mp (sub mem) with lo|hurt
      · exact mem_filter.mpr ⟨lo,sz,inc⟩
      · exact (top (sz.symm.trans (mem_partite.mp (D.damagedRank hurt)).1)).elim
    exact ((Nat.cast_le.mpr (card_le_card inject)).trans (D.low_load gn C)).trans_eq (by ring)

theorem special_rank : D.special⊆partite q n r := union_subset (D.markedDamaged.trans D.damagedRank) D.protectedRank

theorem special_ridge (hg : 0≤γ) (unit : γ≤1) (C : Row q n) (sr : C.card+1=r) :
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
  · exact (D.height live).ne ((mem_partite.mp (D.damagedRank hi)).1)

theorem avoids_protected {E} (safe : E∈D.protectedFaces) {P} (pivot : P∈D.candidates) : ¬P⊆E := by
  intro sub
  rcases mem_union.mp pivot with lo|hi
  · have lt := (D.host.legal P (mem_filter.mp lo).2.1).1
    have ne : P≠E := by intro eq; rw [eq,(mem_partite.mp (D.protectedRank safe)).1] at lt; omega
    exact (mem_filter.mp lo).2.2.1 (D.cleanProtected E safe P (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩))
  · have eq := eq_of_subset_of_card_le sub (((mem_partite.mp (D.protectedRank safe)).1).trans
      ((mem_partite.mp (D.damagedRank hi)).1).symm).le
    exact disjoint_left.mp D.separate hi (eq ▸ safe)

theorem good_clean {T} (good : T∈D.D) {past : Finset (Row q n)} (pr : past⊆D.candidates) :
    Survives (initialHoles (partite q n) D.O r∪past) T := by
  intro P hp inc
  rcases mem_union.mp hp with hole|before
  · exact (mem_filter.mp hole).2.2.2.1 (D.host.downward T (D.sub good) P inc)
  · exact D.avoids_good good (pr before) inc

theorem finished_support {e} (er : e∈partite q n r)
    (clean : Survives (initialHoles (partite q n) D.O r∪D.candidates) e) :
    Robust.GoodFace D.D e ∧ e∉D.damaged := by
  refine ⟨?_,fun h => clean e (mem_union_right _ (mem_union_right _ h)) Subset.rfl⟩
  intro T ht
  by_contra miss
  obtain ⟨P,part,no,good⟩ := minimal_hole D.D miss
  have inside := part.trans ht.subset
  have rank := (card_le_card part).trans_lt ((card_lt_card ht).trans_eq (mem_partite.mp er).1)
  have old := (initial_survives D.host.downward rank (fun _ h => Bulk.Partite.downward er (h.trans inside))).mp
    (fun x hx sub => clean x (mem_union_left _ hx) (sub.trans inside))
  exact clean P (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,old,no,good⟩))) inside

end Data
end DesignThresholds.Precover.Partite
