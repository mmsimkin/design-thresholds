module

public import DesignThresholds.PartiteRecordPlacement
public import DesignThresholds.PhysicalLevel
public import DesignThresholds.PartitePivotObstacles

@[expose] public section

/-! Count the absolute multiplicities of partite lower-rank records after
deleting any obsolete sites. An existing parent occurrence may be used by at
most q*n abstract successors, or by the supplied sparse top-rank degree. -/
noncomputable section
namespace DesignThresholds.PartiteLift
open Finset Template.Signed Replacement
open scoped Classical
variable {q n k : ℕ}
abbrev Physical (q n : ℕ) := Row (Fin q) (Fin n)
abbrev RecordMap (q n : ℕ) := Physical q n→SignedRows (Fin q) (Fin n)

theorem typed_card {K V : Type*} [DecidableEq K] [DecidableEq V] {A : Finset K} {t : Row K V}
    (typed : Typed A t) : t.card=A.card := (card_image_of_injOn typed.2).symm.trans (congrArg card typed.1)

theorem physical_typed {s : Physical q n} {j} (rank : s∈partite q n j) : Typed (s.image Prod.fst) s :=
  ⟨rfl,injOn_of_card_image_eq ((mem_partite.mp rank).2.trans (mem_partite.mp rank).1.symm)⟩

theorem signed_mass {V : Type*} [DecidableEq V] [Fintype V] {k : ℕ} (z : Finset V→₀ℤ)
    (rank : ∀B∈z.support,B.card=k) : (Template.Signed.mass univ k z:ℤ)=mass z := by
  rw [mass_on z (S:=univ.powersetCard k) (fun B hB=>mem_powersetCard.mpr ⟨subset_univ _,rank B hB⟩)]
  simp [Template.Signed.mass]

theorem identity_bound (fixed : Finset (Physical q n)) (rank : fixed⊆partite q n k)
    (qp : 0<q) (C : Physical q n) (small : C.card≤k) :
    (degree fixed C:ℝ)≤(q:ℝ)^k*(n:ℝ)^(k-C.card) := by
  have h := Template.occurrences_through fixed id C small (fun T ht=>(mem_partite.mp (rank ht)).1.ge)
    (b:=1) (fun R sz _=>by
      have inc : fixed.filter (R⊆id ·)⊆{R} := by
        intro S hs
        exact mem_singleton.mpr ((eq_of_subset_of_card_le (mem_filter.mp hs).2 (by
          change S.card≤R.card
          rw [(mem_partite.mp (rank (mem_filter.mp hs).1)).1,sz])).symm)
      exact_mod_cast (card_le_card inc).trans_eq (card_singleton _))
  simp only [Fintype.card_prod,Fintype.card_fin,id_eq,mul_one] at h
  have c := (Nat.choose_le_pow (q*n-C.card) (k-C.card)).trans (Nat.pow_le_pow_left (Nat.sub_le ..) _)
  have cast : (((q*n-C.card).choose (k-C.card):ℕ):ℝ)≤((q:ℝ)*n)^(k-C.card) := by exact_mod_cast c
  rw [mul_pow] at cast
  exact h.trans (cast.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast qp) (Nat.sub_le ..)) (by positivity)))

theorem extensions (Y : Finset (Physical q n)) (rank : Y⊆partite q n (k+1)) (T : Physical q n) (sz : T.card=k) :
    (star Y T).card≤q*n := by
  let pool := (univ : Finset (Fin q×Fin n)).image (fun v=>insert v T)
  have inc : star Y T⊆pool := by
    intro B hb
    obtain ⟨y,sub⟩ := mem_filter.mp hb
    have one : (B\T).card=1 := by rw [card_sdiff_of_subset sub,(mem_partite.mp (rank y)).1,sz];omega
    obtain ⟨v,eq⟩ := card_eq_one.mp one
    exact mem_image.mpr ⟨v,mem_univ _,by rw [←singleton_union,←eq,sdiff_union_of_subset sub]⟩
  exact (card_le_card inc).trans (card_image_le.trans_eq (by simp))

def inputs (P : RecordMap q n) (S : Physical q n) : Data q n := fun I=>P (restrict I S)

structure LocalRecord (P : RecordMap q n) (S : Physical q n) (G : Set (Physical q n))
    (k width : ℕ) (z : SignedRows (Fin q) (Fin n)) (fresh : Physical q n) : Prop where
  marginal_eq : ∀ I⊆S.image Prod.fst,marginal I z=if I=S.image Prod.fst then z else inputs P S I
  inclusion_eq : ∀j<k+1,inclusion j z=∑ I∈(S.image Prod.fst).powersetCard j,inputs P S I
  cost : mass z≤width
  rank : ∀t∈z.support,Typed (S.image Prod.fst) t
  good : ∀t∈z.support,t∈G
  owner : ∀t∈z.support,∃T∈partite q n k,T⊆S ∧ ∃u∈(P T).support,u.card=k ∧ t\fresh⊆u

/-- One power of n per abstract one-vertex extension; fixed identity rows
are counted separately. A smaller extension cap gives the top-rank gain. -/
theorem old_load (P v : RecordMap q n) (W : Physical q n→Physical q n) (sites : Finset (Physical q n))
    (legal : sites⊆partite q n (k+1)) (G : Set (Physical q n)) {width : ℕ}
    (records : ∀S∈sites,LocalRecord P S G k width (v S) (W S))
    {K α η : ℝ} (nonneg : 0≤K) (a0 : 0≤α) (e0 : 0≤η)
    (exts : ∀T∈partite q n k,((star sites T).card:ℝ)≤α*η*n)
    (lower : ∀ C : Physical q n,C.card≤k → (∑T∈partite q n k,(signedDegree univ k (P T) C:ℝ))≤K*(n:ℝ)^(k-C.card))
    (C : Physical q n) :
    ((∑S∈sites,signedOldDegree univ (W S) (k+1) (v S) C):ℝ)≤(K*α*width)*η*(n:ℝ)^(k+1-C.card) := by
  apply signed_old_charge_scaled_on (partite q n k) univ sites W (fun t=>P t) (fun s=>v s) width _ _ a0 e0 nonneg exts lower
  · intro S hs
    have size (t) (ht:t∈(v S).support) := (typed_card ((records S hs).rank t ht)).trans (mem_partite.mp (legal hs)).2
    exact_mod_cast (signed_mass (v S) size).le.trans (records S hs).cost
  · intro S hs t nonzero
    obtain ⟨T,hT,sub,u,hu,sz,inc⟩ := (records S hs).owner t (Finsupp.mem_support_iff.mpr nonzero)
    exact ⟨T,hT,sub,u,mem_powersetCard.mpr ⟨subset_univ _,sz⟩,Finsupp.mem_support_iff.mp hu,inc⟩

end DesignThresholds.PartiteLift
