module

public import DesignThresholds.PartiteFinish

@[expose] public section

/-! The physical preparation assumptions before subtracting the installed
absorber. Its response to the empty leftover certifies partite balance
of the subtracted demand. -/
noncomputable section
open scoped Classical
namespace DesignThresholds.Precover.Partite
open Finset
variable {n q r lam : ℕ} {ζ γ β Bstar : ℝ}

/-- Finite outputs required from the installation, final deletion complex and
reserve thinning before any final main or auxiliary indicators are sampled.
The reserve supply here is measured before forbidding the installed layers. -/
structure Installed (q r n : ℕ) (ζ γ β Bstar : ℝ) (O : Set (Row q n)) (m : Row q n→ℕ)
    (Z layers : Finset (Row q n)) where
  good : Set (Row q n)
  A : Finset (Row q n)
  Y : Finset (Row q n)
  damage : Finset (Row q n)
  goodSub : good⊆O
  emptyGood : ∅∈good
  down : ∀ I∈good,∀ T⊆I,T∈good
  removed : ∀ C∈good,C.card+1<r →
    ∀ i : Fin q, (((Bulk.Partite.part n i).filter (fun v => v∉C ∧ insert v C∈O ∧ insert v C∉good)).card:ℝ)≤γ^(r+1)*n
  damageRank : damage⊆partite q n r
  damageGood : ∀ f∈damage,Robust.GoodFace good f
  damageSparse : ∀ C : Row q n,C.card+1=r → (degree damage C:ℝ)≤γ^(r+1)*n
  reserveRank : Y⊆partite q n r
  reserveGood : ∀ f∈Y,Robust.GoodFace good f
  reservePositive : ∀ f∈Y,0< m f
  reserveSparse : ∀ C : Row q n,C.card+1=r → (degree Y C:ℝ)≤γ*n
  discrepancy : ∀e∈partite q n (r-1),∀I∈ordinary q r,∀J∈ordinary q r,e.image Prod.fst⊆I → e.image Prod.fst⊆J →
    |ReserveThinning.faceProjection I e Y-ReserveThinning.faceProjection J e Y|≤Bstar*Real.sqrt (n*Real.log n)
  apart : Disjoint A Y
  affordable : ∀ f∈A,0< m f
  absorberLoad : ∀ C∈partite q n (r-1),ζ*n+degree A C≤γ*n
  sampledRank : layers⊆partite q n q
  sampledLoad : ∀ e∈partite q n r,ζ*(n:ℝ)^(q-r)+degree layers e≤γ*(n:ℝ)^(q-r)
  sampledReserveLoss : ∀ e∈partite q n r,(degree layers e:ℝ)≤β*(n:ℝ)^(q-r)/2
  supply : ∀ e∈partite q n r,Robust.GoodFace good e → e∉damage →
    β*(n:ℝ)^(q-r)≤(ReserveThinning.central (Bulk.Partite.host q Z) Y r e).card
  activate : ∀ L⊆Y,Robust.Balanced q r n (fun e=>if e∈L then 1 else 0) →
    ∃ W⊆layers \ Z,RefinedAbsorption.IsDecomposition q r (A∪L) W

namespace Installed
variable {O : Set (Row q n)} {m : Row q n→ℕ} {Z layers : Finset (Row q n)}
    (I : Installed q r n ζ γ β Bstar O m Z layers)

def reduced (e : Row q n) := m e-if e∈I.A then 1 else 0

theorem subtract_balanced (orig : Robust.Balanced q r n m) :
    Robust.Balanced q r n I.reduced := by
  have empty : Robust.Balanced q r n (fun f : Row q n=>if f∈(∅ : Finset (Row q n)) then 1 else 0) := by
    intro i _ I _ S _ T _ _ _
    simp [Robust.projection]
  exact balanced_after_installation m orig I.affordable I.sampledRank
    (by simpa only [union_empty] using I.activate ∅ (empty_subset _) empty)

theorem reduced_host (original : Robust.Instance (partite q n) (Robust.partClasses q n) q r lam n ζ O m Z) (tol : ζ≤γ) :
    Robust.Instance (partite q n) (Robust.partClasses q n) q r lam n γ O I.reduced (Z∪layers) := by
  refine ⟨original.empty_good,original.legal,original.downward,fun C hC sz L hL =>
    (original.extensions C hC sz L hL).trans (mul_le_mul_of_nonneg_right tol (Nat.cast_nonneg _)),
    fun f => (Nat.sub_le ..).trans (original.bounded f),?_,?_,union_subset original.forbidden I.sampledRank,?_⟩
  · intro e pos
    apply original.supported e
    exact fun zero => pos (by simp [reduced,zero])
  · intro C rank
    have sub : star (Robust.defects O (partite q n r) I.reduced lam) C⊆
        star (Robust.defects O (partite q n r) m lam) C∪star I.A C := by
      intro e he
      obtain ⟨bad,through⟩ := mem_filter.mp he
      obtain ⟨face,good,unusual⟩ := mem_filter.mp bad
      by_cases charged : e∈I.A
      · exact mem_union_right _ (mem_filter.mpr ⟨charged,through⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨face,good,by simpa [reduced,charged] using unusual⟩,through⟩)
    have bound : (degree (Robust.defects O (partite q n r) I.reduced lam) C:ℝ) ≤
        degree (Robust.defects O (partite q n r) m lam) C+degree I.A C := by
      exact_mod_cast (card_le_card sub).trans (card_union_le ..)
    exact bound.trans ((add_le_add (original.sparse C rank) le_rfl).trans (I.absorberLoad C rank))
  · intro e face
    have cap : (degree (Z∪layers) e:ℝ) ≤ degree Z e+degree layers e := by
      unfold degree;rw [filter_union];exact_mod_cast card_union_le ..
    exact cap.trans ((add_le_add (original.forbidden_degree e face) le_rfl).trans (I.sampledLoad e face))

theorem reduced_on_reserve {e} (he : e∈I.Y) : 0<I.reduced e := by
  have free : e∉I.A := fun h => disjoint_left.mp I.apart h he
  simpa [reduced,free] using I.reservePositive e he

/-- The damaged reserve faces are marked and its remaining faces protected. -/
def data (original : Robust.Instance (partite q n) (Robust.partClasses q n) q r lam n ζ O m Z)
    (div : Robust.Balanced q r n m) (tol : ζ≤γ) : Data q r lam n γ where
  O := O
  D := I.good
  initial := I.reduced
  forbidden := Z∪layers
  damaged := I.damage
  protectedFaces := I.Y \ I.damage
  marked := I.Y∩I.damage
  host := I.reduced_host original tol
  balanced := I.subtract_balanced div
  sub := I.goodSub
  emptyD := I.emptyGood
  downward := I.down
  newHoles := I.removed
  damagedRank := I.damageRank
  cleanDamaged := I.damageGood
  sparseDamage := I.damageSparse
  protectedRank := sdiff_subset.trans I.reserveRank
  cleanProtected := fun f h => I.reserveGood f (mem_sdiff.mp h).1
  sparseProtected := fun C sz => (Nat.cast_le.mpr (degree_mono sdiff_subset C)).trans (I.reserveSparse C sz)
  separate := disjoint_left.mpr (fun _ hd h => (mem_sdiff.mp h).2 hd)
  markedDamaged := inter_subset_right
  positiveMarked := fun _ h => I.reduced_on_reserve (mem_inter.mp h).1

theorem special_eq (original : Robust.Instance (partite q n) (Robust.partClasses q n) q r lam n ζ O m Z)
    (div : Robust.Balanced q r n m) (tol : ζ≤γ) :
    (I.data original div tol).special=I.Y := by
  ext e
  simp [Data.special,data]

theorem preparation (original : Robust.Instance (partite q n) (Robust.partClasses q n) q r lam n ζ O m Z)
    (div : Robust.Balanced q r n m) (tol : ζ≤γ) :
    Nonempty (Preparation (I.data original div tol) m Z layers (β/2)) := by
  let D := I.data original div tol
  have special : D.special=I.Y := I.special_eq original div tol
  refine ⟨⟨I.A,special.symm ▸ I.apart,div,I.affordable,rfl,rfl,I.sampledRank,?_,?_,?_⟩⟩
  · intro e h
    exact I.reduced_on_reserve (mem_sdiff.mp h).1
  · intro e rank good undamaged
    change (β/2)*(n:ℝ)^(q-r) ≤ (ReserveThinning.central (Bulk.Partite.host q (Z∪layers)) D.special r e).card
    rw [special]
    let old := ReserveThinning.central (Bulk.Partite.host q Z) I.Y r e
    let new := ReserveThinning.central (Bulk.Partite.host q (Z∪layers)) I.Y r e
    have cover : old⊆new∪star layers e := by
      intro Q hQ
      obtain ⟨inHost,root,others⟩ := mem_filter.mp hQ
      obtain ⟨legal,ok⟩ := mem_sdiff.mp inHost
      by_cases sampled : Q∈layers
      · exact mem_union_right _ (mem_filter.mpr ⟨sampled,(mem_powersetCard.mp root).1⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨legal,by simp [ok,sampled]⟩,root,others⟩)
    have cap : (old.card:ℝ)≤new.card+degree layers e := by exact_mod_cast (card_le_card cover).trans (card_union_le ..)
    have count := I.supply e rank good undamaged
    have loss := I.sampledReserveLoss e rank
    change _≤(old.card:ℝ) at count
    change _≤(new.card:ℝ)
    linarith only [count,cap,loss]
  · intro L part admissible
    exact I.activate L (special ▸ part) admissible

end Installed

/-- Reduction from the original robust input and the certified physical
outputs of preparation, before the precover demand is defined. -/
theorem installed_partite_finish {q r lam : ℕ} (hr : 1≤r) (rq : r<q) (hl : 1≤lam)
    (lower : ∀ j,1≤j → j<r → Robust.PartiteInput (q-j) (r-j) lam) {a ψ : ℝ} (ap : 0<a) (ψp : 0<ψ) :
    ∃ γ₀ C : ℝ, 0<γ₀ ∧ 0<C ∧ ∀ β Bstar : ℝ,0<β → 0≤Bstar → ∀ γ : ℝ,0<γ → γ≤γ₀ → ∀ ε : ℝ,0<ε →
    ∀ᶠ n : ℕ in Filter.atTop, ∀ ζ : ℝ,ζ≤γ → ∀ (O : Set (Row q n)) (m : Row q n→ℕ)
      (Z layers : Finset (Row q n)),Robust.Instance (partite q n) (Robust.partClasses q n) q r lam n ζ O m Z →
      Robust.Balanced q r n m → Nonempty (Installed q r n ζ γ β Bstar O m Z layers) →
      finalFailure q r m Z layers (rate (q-r) n 1 (r+a+ψ)) (Bulk.Ordinary.auxiliaryRate (q-r) n C) ≤
        ε*(n:ℝ)^(-a) := by
  obtain ⟨g,C,hg,hC,post⟩ := prepared_partite_finish hr rq hl lower ap ψp
  refine ⟨g,C,hg,hC,?_⟩
  intro β Bstar hp bp γ pos small ε eps
  filter_upwards [post (β/2) Bstar (half_pos hp) bp γ pos small ε eps] with n full
  intro ζ tol O m Z layers inst div installed
  obtain ⟨I⟩ := installed
  obtain ⟨finish⟩ := I.preparation inst div tol
  apply full (I.data inst div tol) m Z layers finish
  rw [I.special_eq inst div tol]
  exact I.discrepancy

end DesignThresholds.Precover.Partite
