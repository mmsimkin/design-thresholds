module

public import DesignThresholds.PartitePivotObstacles

@[expose] public section

/-! The genuine exclusions at a transversal pivot. Old and used blocks,
persistent holes, injuries on side faces and saturated lower sets are
charged separately to their physical stars. -/
noncomputable section
open scoped Classical
namespace DesignThresholds.Precover.Partite
open Finset Cascade
variable {q r n lam : ℕ}

structure Restrictions (q n : ℕ) where
  original : Finset (Row q n)
  used : Finset (Row q n)
  past : Finset (Row q n)
  special : Finset (Row q n)

namespace Restrictions
variable (F : Restrictions q n)

def records (r : ℕ) (O : Set (Row q n)) := initialHoles (partite q n) O r ∪ F.past
def rejects (r lam : ℕ) (γ : ℝ) (O : Set (Row q n)) (m : Row q n→ℕ) (S Q : Row q n) :=
  Q∈F.original ∨ Q∈F.used ∨ ¬Survives (F.records r O) Q ∨
    (∃T∈saturated r γ F.used,T⊆Q ∧ r<(S∪T).card) ∨
      ∃e∈Q.powersetCard r,¬ S⊆e ∧ (m e≠lam ∨ e∈F.special)

def forbidden (r lam : ℕ) (γ : ℝ) (O : Set (Row q n)) (m : Row q n→ℕ) (S : Row q n) :=
  (star (partite q n q) S).filter fun Q =>
    (∀ e∈Q.powersetCard r,S⊆e → m e≠0) ∧ F.rejects r lam γ O m S Q

theorem zero_degree {γ : ℝ} (O : Set (Row q n)) (m : Row q n→ℕ) {S e : Row q n}
    (size : e.card=r) (through : S⊆e) (zero : m e=0) : degree (F.forbidden r lam γ O m S) e=0 := by
  apply card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
  intro Q hQ
  obtain ⟨inc,sub⟩ := mem_filter.mp hQ
  exact (mem_filter.mp inc).2.1 e (mem_powersetCard.mpr ⟨sub,size⟩) through zero

private def obstacles (r lam : ℕ) (O : Set (Row q n)) (m : Row q n→ℕ) :=
  F.records r O ∪ (liveDefects r lam (F.records r O) m ∪ F.special)

theorem residual_defect_degree {γ : ℝ} {O : Set (Row q n)} {m : Row q n→ℕ}
    (data : Robust.Instance (partite q n) (Robust.partClasses q n) q r lam n γ O m F.original)
    (usedRank : F.used⊆partite q n q) {R : Row q n} (rank : R∈partite q n (r-1))
    (budget : (degree F.used R:ℝ)≤γ*n) :
    (degree (liveDefects r lam (F.records r O) (fun e=>m e-degree F.used e)) R:ℝ)≤(1+(q.choose r:ℝ))*(γ*n) := by
  let B := (partite q n r).filter (Robust.GoodFace O)
  have old : B.filter (fun e=>m e≠lam)=Robust.defects O (partite q n r) m lam := by ext e;simp [B,Robust.defects,and_assoc]
  have sub : liveDefects r lam (F.records r O) (fun e=>m e-degree F.used e)⊆B.filter (fun e=>m e-degree F.used e≠lam) := by
    intro e he
    obtain ⟨face,ok,wrong⟩ := mem_filter.mp he
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨face,?_⟩,wrong⟩
    intro T strict
    apply (initial_survives data.downward ((card_lt_card strict).trans_eq (mem_partite.mp face).1)
      (fun _ ht => Bulk.Partite.downward face (ht.trans strict.subset))).mp
    exact fun x hx sub => ok x (mem_union_left _ hx) (sub.trans strict.subset)
  have d := Precover.residual_defects B F.used (fun _ h => (mem_partite.mp (usedRank h)).1)
    (fun _ h => (mem_partite.mp (mem_filter.mp h).1).1) m R (lam:=lam)
  rw [old] at d
  apply (Nat.cast_le (α:=ℝ).mpr ((degree_mono sub R).trans d)).trans
  push_cast
  have initial := data.sparse R rank
  nlinarith only [initial,mul_le_mul_of_nonneg_right budget (Nat.cast_nonneg (q.choose r) (α:=ℝ))]

theorem live_defect_load {γ : ℝ} (gn : 0≤γ) {O : Set (Row q n)} {m : Row q n→ℕ}
    (data : Robust.Instance (partite q n) (Robust.partClasses q n) q r lam n γ O m F.original)
    (usedRank : F.used⊆partite q n q)
    (budget : ∀R∈partite q n (r-1), Survives (F.records r O) R → (degree F.used R:ℝ)≤γ*n)
    (T : Row q n) :
    extensionLoad (liveDefects r lam (F.records r O) (fun e=>m e-degree F.used e)) T≤(1+(q.choose r:ℝ))*(γ*n) := by
  apply Bulk.Partite.top_load (filter_subset ..) (by positivity) _ T
  intro R rk
  by_cases ok : Survives (F.records r O) R
  · exact F.residual_defect_degree data usedRank rk (budget R rk ok)
  · have emp : ((liveDefects r lam (F.records r O) (fun e=>m e-degree F.used e)).filter (R⊆·))=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨row,sub⟩ := mem_filter.mp he
      exact ok (fun P hp inside => (mem_filter.mp row).2.1 P hp (inside.trans sub))
    simp only [liveDefects] at emp
    rw [degree,emp,card_empty,Nat.cast_zero];positivity

private theorem cover (O : Set (Row q n)) (m : Row q n→ℕ) {γ : ℝ} {S E : Row q n} (er : E.card=r)
    (se : S⊆E) (clean : Survives (F.records r O) E) :
    star (F.forbidden r lam γ O m S) E ⊆ (star F.original E∪star F.used E)∪
      (obstructed E (F.obstacles r lam O m) ∪ obstructed E (saturated r γ F.used)) := by
  intro Q hQ
  obtain ⟨inB,through⟩ := mem_filter.mp hQ
  obtain ⟨block,_,bad⟩ := mem_filter.mp inB
  have legal := (mem_filter.mp block).1
  have root : Q∈star (partite q n q) E := mem_filter.mpr ⟨legal,through⟩
  rcases bad with orig|used|dirty|⟨T,sat,hit,big⟩|⟨e,rank,side,injury⟩
  · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨orig,through⟩))
  · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨used,through⟩))
  · obtain ⟨P,rec,sub⟩ : ∃P∈F.records r O,P⊆Q := by simpa [Survives] using dirty
    exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨root,P,mem_union_left _ rec,sub,clean P rec⟩))
  · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨root,T,sat,hit,fun sub =>
      big.not_ge ((card_le_card (union_subset se sub)).trans_eq er)⟩))
  · obtain ⟨inside,sz⟩ := mem_powersetCard.mp rank
    have out : ¬e⊆E := fun sub => side ((eq_of_subset_of_card_le sub (er.trans sz.symm).le) ▸ se)
    apply mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨root,?_⟩))
    rcases injury with wrong|marked
    · by_cases ok : Survives (F.records r O) e
      · exact ⟨e,mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨sz ▸ Bulk.Partite.downward legal inside,ok,wrong⟩)),inside,out⟩
      · obtain ⟨P,rec,sub⟩ : ∃P∈F.records r O,P⊆e := by simpa [Survives] using ok
        exact ⟨P,mem_union_left _ rec,sub.trans inside,clean P rec⟩
    · exact ⟨e,mem_union_right _ (mem_union_right _ marked),inside,out⟩

def exclusionCoeff (q r : ℕ) : ℝ :=
  2+(r+1:ℕ)*(2:ℝ)^r*((q:ℝ)^r*(q+4+(q.choose r:ℝ))+2*(2:ℝ)^q)

theorem exclusion {γ : ℝ} {O : Set (Row q n)} {m : Row q n→ℕ} (hr : 1≤r) (rq : r<q) (gp : 0<γ) (unit : γ≤1)
    (np : 1≤n) (large : (lam:ℝ)≤γ*n)
    (host : Robust.Instance (partite q n) (Robust.partClasses q n) q r lam n γ O m F.original)
    (usedRank : F.used⊆partite q n q) (fit : ∀e∈partite q n r,degree F.used e≤m e)
    (pr : ∀P∈F.past,P.card≤r) (sr : F.special⊆partite q n r)
    (pl : ∀T,extensionLoad F.past T≤γ*n) (sl : ∀T,extensionLoad F.special T≤2*(γ*n))
    (budget : ∀T,T.card<r → Survives (F.records r O) T → (degree F.used T:ℝ)≤(γ*n)^(r-T.card))
    {S E : Row q n} (face : E∈partite q n r) (se : S⊆E) (ok : Survives (F.records r O) E) :
    (degree (F.forbidden r lam γ O (fun e=>m e-degree F.used e) S) E:ℝ) ≤
      exclusionCoeff q r*γ*(n:ℝ)^(q-r) := by
  let m' := fun e=>m e-degree F.used e
  have er := (mem_partite.mp face).1
  have size := card_le_card (F.cover O m' (lam:=lam) (γ:=γ) er se ok)
  have num := size.trans ((card_union_le ..).trans (Nat.add_le_add (card_union_le ..) (card_union_le ..)))
  have rk (P) (hp : P∈F.obstacles r lam O m') : P.card≤r := by
    rcases mem_union.mp hp with basic|late
    · rcases mem_union.mp basic with hole|early
      · exact (mem_filter.mp hole).2.1.le
      · exact pr P early
    · rcases mem_union.mp late with bad|marked
      · exact (mem_partite.mp (mem_filter.mp bad).1).1.le
      · exact (mem_partite.mp (sr marked)).1.le
  have dl (T) := F.live_defect_load gp.le host usedRank (fun R rk live => by
    have sz := (mem_partite.mp rk).1
    have a := budget R (by omega) live
    simpa only [show r-R.card=1 by omega,pow_one] using a) T
  have cap (T) : extensionLoad (F.obstacles r lam O m') T≤((q:ℝ)+4+q.choose r)*(γ*n) := by
    have h := Bulk.Partite.union_load (F.records r O) (liveDefects r lam (F.records r O) m' ∪ F.special) T
    have lo := Bulk.Partite.union_load (initialHoles (partite q n) O r) F.past T
    have hi := Bulk.Partite.union_load (liveDefects r lam (F.records r O) m') F.special T
    change _≤_ at h
    exact h.trans ((add_le_add (lo.trans (add_le_add (Bulk.Partite.holes_load host gp.le T) (pl T)))
      (hi.trans (add_le_add (dl T) (sl T)))).trans_eq (by ring))
  have past := sparse_obstruction E (F.obstacles r lam O m') (by omega) rk
    (δ:=((q:ℝ)+4+q.choose r)*γ) (by positivity) (fun T=> (cap T).trans_eq (by ring))
  have sat := saturated_obstruction F.used usedRank E er gp unit (by omega) (fun T sub small =>
    budget T small (fun L hL inc => ok L hL (inc.trans sub)))
  have original := host.forbidden_degree E face
  have used := Nat.cast_le (α:=ℝ).mpr ((fit E face).trans (host.bounded E))
  have self : (n:ℝ)≤(n:ℝ)^(q-r) := le_self_pow₀ (by exact_mod_cast np) (by omega)
  have lp := large.trans (mul_le_mul_of_nonneg_left self gp.le)
  rw [er] at past
  apply (Nat.cast_le (α:=ℝ).mpr num).trans
  push_cast
  apply (add_le_add (add_le_add original (used.trans lp)) (add_le_add past sat)).trans_eq
  simp only [exclusionCoeff];ring

end Restrictions
end DesignThresholds.Precover.Partite
