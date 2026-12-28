module

public import DesignThresholds.PartitePrecover
public import DesignThresholds.PartiteBulk

@[expose] public section

/-! Partite §8 geometry after precover, with positive reserve, residual
admissibility and physical freshness of every eligible main indicator. -/
noncomputable section
open scoped Classical
namespace DesignThresholds.Precover.Partite.Data
open Finset
variable {n q r lam : ℕ} {γ : ℝ} (D : Data q r lam n γ)

def remainder (P : Finset (Row q n)) (e : Row q n) := D.initial e-degree P e

def postTolerance (q r : ℕ) (γ : ℝ) := (2+(q.choose r:ℝ))*γ

theorem post_balanced {P} (out : D.Packing P) : Robust.Balanced q r n (D.remainder P) :=
  Robust.balanced_sub_degree D.balanced (out.legal.trans sdiff_subset) out.fit

theorem reserve_positive {P} (out : D.Packing P) (protectedPos : ∀ e∈D.protectedFaces,0<D.initial e)
    {e} (live : e∈D.special) : 0<D.remainder P e := by
  rcases mem_union.mp live with m|p
  · change 0<D.initial e-degree P e
    rw [out.marks e m];exact Nat.zero_lt_one
  · simpa [remainder,out.protects e p] using protectedPos e p

theorem positive_unmarked {P} (out : D.Packing P) {e}
    (live : e∈Bulk.Partite.faces r (D.remainder P) D.special) :
    Robust.GoodFace D.D e ∧ e∉D.damaged := by
  obtain ⟨_,pos⟩ := mem_filter.mp live
  have positive : D.remainder P e≠0 := by
    intro z
    simp [Bulk.Fractional.residual,z] at pos
  rcases (out.support e positive).2 with marked|yes
  · have one : D.remainder P e=1 := out.marks e marked
    have inY : e∈D.special := mem_union_left _ marked
    simp [Bulk.Fractional.residual,one,inY] at pos
  · exact yes

theorem untouched_main (rq : r≤q) {P} (out : D.Packing P) :
    Bulk.Partite.blocks r (D.remainder P) D.special (D.forbidden∪P) ⊆ partite q n q \ D.exposed := by
  intro t ht
  obtain ⟨good,allFaces⟩ := mem_filter.mp ht
  obtain ⟨rank,_⟩ := mem_sdiff.mp good
  refine mem_sdiff.mpr ⟨rank,?_⟩
  intro exposed
  obtain ⟨_,S,pivot,inside⟩ := mem_filter.mp exposed
  have room : r≤t.card := rq.trans_eq ((mem_partite.mp rank).1).symm
  obtain ⟨e,se,part,size⟩ := exists_subsuperset_card_eq inside (D.pivot_rank pivot) room
  obtain ⟨clean,undamaged⟩ := D.positive_unmarked out (allFaces (mem_powersetCard.mpr ⟨part,size⟩))
  rcases mem_union.mp pivot with low|hit
  · have ss := (D.host.legal S (mem_filter.mp low).2.1).1
    have ne : S≠e := fun eq => ss.ne (eq ▸ size)
    exact (mem_filter.mp low).2.2.1 (clean S (Finset.ssubset_iff_subset_ne.mpr ⟨se,ne⟩))
  · exact undamaged ((eq_of_subset_of_card_le se (size.trans ((mem_partite.mp (D.damagedRank hit)).1).symm).le) ▸ hit)

/-- The good complex is now the final D and old precover choices join the
forbidden physical blocks. Every defect and degree bound follows from the
input geometry and the actual packing. -/
theorem post_instance (rq : r<q) (hg : 0≤γ) (unit : γ≤1) (hn : 1≤n) (room : (lam:ℝ)≤γ*n)
    {P} (out : D.Packing P) :
    Robust.Instance (partite q n) (Robust.partClasses q n) q r lam n (postTolerance q r γ) D.D (D.remainder P) (D.forbidden∪P) := by
  have factor : (2:ℝ)*γ≤postTolerance q r γ := by
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) hg
  have eta : γ^(r+1)≤γ := by simpa using pow_le_pow_of_le_one hg unit (by omega : 1≤r+1)
  refine ⟨D.emptyD,fun I h => D.host.legal I (D.sub h),D.downward,?_,fun e => (Nat.sub_le ..).trans (D.host.bounded e),
    ?_,?_,union_subset D.host.forbidden (out.legal.trans sdiff_subset),?_⟩
  · intro I hI size L hL
    obtain ⟨i,_,rfl⟩ := mem_image.mp hL
    let L := (Bulk.Partite.part n i)
    have eq : univ.filter (fun x : Fin q×Fin n => x.1=i) = L := by ext v;simp [L]
    rw [eq]
    let orig := Robust.missing D.O (partite q n) I L
    let extra := L.filter (fun v => v∉I ∧ insert v I∈D.O ∧ insert v I∉D.D)
    have sub : Robust.missing D.D (partite q n) I L⊆orig∪extra := by
      intro v hv
      obtain ⟨inL,off,legal,bad⟩ := mem_filter.mp hv
      by_cases ok : insert v I∈D.O
      · exact mem_union_right _ (mem_filter.mpr ⟨inL,off,ok,bad⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨inL,off,legal,ok⟩)
    have b := Nat.cast_le (α:=ℝ).mpr ((card_le_card sub).trans (card_union_le ..))
    rw [Nat.cast_add] at b
    have h1 := D.host.extensions I (D.sub hI) size _ (Bulk.Partite.part_member i)
    have h2 := (D.newHoles I hI size i).trans (mul_le_mul_of_nonneg_right eta (Nat.cast_nonneg _))
    apply b.trans ((add_le_add h1 h2).trans ?_)
    rw [←two_mul,←mul_assoc];gcongr
  · intro e pos
    obtain ⟨rank,mark|good⟩ := out.support e pos
    · exact ⟨rank,D.cleanDamaged e (D.markedDamaged mark)⟩
    · exact ⟨rank,good.1⟩
  · intro C ridge
    apply (out.defects C ridge).trans
    dsimp [postTolerance]
    gcongr
    norm_num
  · intro e rank
    have cap := (Nat.cast_le (α:=ℝ).mpr (out.fit e rank)).trans (Nat.cast_le.mpr (D.host.bounded e))
    have sq : (n:ℝ)≤(n:ℝ)^(q-r) := le_self_pow₀ (by exact_mod_cast hn) (by omega)
    have bound := cap.trans (room.trans (mul_le_mul_of_nonneg_left sq hg))
    have add : (degree (D.forbidden∪P) e:ℝ)≤degree D.forbidden e+degree P e := by
      unfold degree;rw [filter_union];exact_mod_cast card_union_le ..
    apply add.trans ((add_le_add (D.host.forbidden_degree e rank) bound).trans ?_)
    rw [←two_mul,←mul_assoc];gcongr

/-- At most λ central physical reserve extensions per root have already been
used by precover. All positive nonreserve faces are among the undamaged roots
whose supply was certified before main sampling. -/
theorem post_reserve {β : ℝ} (enough : (lam:ℝ)≤β*(n:ℝ)^(q-r)/2)
    (supply : ∀ e∈partite q n r, Robust.GoodFace D.D e → e∉D.damaged →
      β*(n:ℝ)^(q-r) ≤ (ReserveThinning.central (Bulk.Partite.host q D.forbidden) D.special r e).card)
    {P} (out : D.Packing P) {e} (live : e∈Bulk.Partite.faces r (D.remainder P) D.special) :
    (β/2)*(n:ℝ)^(q-r) ≤
      (ReserveThinning.central (Bulk.Partite.host q (D.forbidden∪P)) D.special r e).card := by
  let old := ReserveThinning.central (Bulk.Partite.host q D.forbidden) D.special r e
  let new := ReserveThinning.central (Bulk.Partite.host q (D.forbidden∪P)) D.special r e
  have charge : old⊆new∪star P e := by
    intro Q hQ
    obtain ⟨inH,f,rest⟩ := mem_filter.mp hQ
    obtain ⟨sz,ok⟩ := mem_sdiff.mp inH
    by_cases selected : Q∈P
    · exact mem_union_right _ (mem_filter.mpr ⟨selected,(mem_powersetCard.mp f).1⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨sz,by simp [ok,selected]⟩,f,rest⟩)
  have est : (old.card:ℝ) ≤ new.card+degree P e := by exact_mod_cast (card_le_card charge).trans (card_union_le ..)
  have face := (mem_filter.mp live).1
  obtain ⟨good,safe⟩ := D.positive_unmarked out live
  have lower := supply e face good safe
  have cap := (Nat.cast_le (α:=ℝ).mpr (out.fit e face)).trans (Nat.cast_le.mpr (D.host.bounded e))
  change _≤(new.card:ℝ)
  change _≤(old.card:ℝ) at lower
  linarith only [lower,est,cap,enough]

end DesignThresholds.Precover.Partite.Data
