module

public import DesignThresholds.PhysicalAtoms
public import DesignThresholds.ListSiteBounds
public import DesignThresholds.PredicateTransport

@[expose] public section

/-! Uniform source charges and simultaneous piece choices on a physical
filling list, including faces with no terminals. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset PartiteLift Choices
open scoped Classical
variable {q h n : ℕ} [NeZero n]
local notation "Face" => Physical q n

private theorem valid_root {F T : Type} [Fintype T] {rows : T→Finset F} {X : Finset F}
    (G : Network rows X) (pool : Finset F) (xr : X⊆pool) (legal : ∀ t,rows t⊆pool)
    (cap : ∀ f,Fintype.card (At G f)≤1171*(2*(univ.filter (fun t=>f∈rows t)).card+(if f∈X then 1 else 0)))
    (a : Atom G) : a.1∈pool := by
  by_contra no
  have nil : univ.filter (fun t=>a.1∈rows t)=∅ := eq_empty_iff_forall_notMem.mpr (fun t ht=>no (legal t (mem_filter.mp ht).2))
  have cost := cap a.1
  have zero : 1171*(2*(univ.filter (fun t=>a.1∈rows t)).card+(if a.1∈X then 1 else 0))=0 := by simp [nil,show a.1∉X from fun hx=>no (xr hx)]
  have bound := cost.trans_eq zero
  have p : 0<Fintype.card (At G a.1) := Fintype.card_pos_iff.mpr ⟨a.2⟩
  omega

private theorem charge_arithmetic {atoms ticks guests d w : ℕ} {p : ℝ}
    (cost : atoms≤1171*(2*(ticks*d)+guests))
    (block : (ticks:ℝ)≤p) (face : (guests:ℝ)≤p) :
    (atoms:ℝ)*w≤((1171*(2*d+1)*w : ℕ):ℝ)*p := by
  have ss := Nat.cast_le (α:=ℝ).mpr cost
  push_cast at ss ⊢
  have terms := add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right block (Nat.cast_nonneg d)) (show (0:ℝ)≤2 by norm_num)) face
  have bound := ss.trans (mul_le_mul_of_nonneg_left terms (show (0:ℝ)≤1171 by norm_num))
  exact (mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg w)).trans_eq (by ring)

set_option maxHeartbeats 800000 in
theorem list_network (X : Finset Face) (xr : X⊆partite q n (h+1))
    (L : (Fin q→Fin n)→ℕ) (fills : Fills (h+1) (faceCapacity X) L) (ξ : ℝ)
    (ticks : ∀ C : Face,C.card≤h → ((univ.filter (fun t : UnitIndex L => C⊆listBlock t)).card:ℝ)≤ξ*(n:ℝ)^(h+1-C.card))
    (xdeg : ∀ C : Face,C.card≤h → (degree X C:ℝ)≤ξ*(n:ℝ)^(h+1-C.card)) :
    ∃ G : Network (listRows L (h+1)) X,
      (∀ a : Atom G,a.1∈partite q n (h+1)) ∧
      (∀ j : Piece G,(members G j).card≤ max (q.choose (h+1)) 2) ∧
      (∀ a : Atom G,(univ.filter (fun j => a∈members G j)).card≤120) ∧
      (∀ C : Face,C.card≤h → ((univ.filter (fun a : Atom G => C⊆a.1)).card:ℝ)*copyWidth q (h+1)≤
        copySource q (h+1)*ξ*(n:ℝ)^(h+1-C.card)) ∧
      ∀ Y⊆X,Robust.Balanced q (h+1) n (fun e => if e∈Y then 1 else 0) →
        ∃ U : Finset (Piece G),∀ a : Atom G,(U.filter (fun j => a∈members G j)).card=if actual G a=true ∧ a.1∉Y then 0 else 1 := by
  let r := h+1
  let d := q.choose r
  obtain ⟨G,localCost,width,partners,choose⟩ := piece_system (listRows L r) X d (fun t => (listRows_size L t).le)
  refine ⟨G,valid_root G _ xr (listRows_rank L) localCost,width,?_,?_,?_⟩
  · intro a
    apply le_trans _ (partners a)
    apply le_of_eq
    with_reducible exact PredicateTransport.univ_filter_card (fun _=>Iff.rfl)
  · intro C small
    let p := ξ*(n:ℝ)^(r-C.card)
    have s := site_cost G localCost d (fun t => (listRows_size L t).le) (C⊆·) (fun t => C⊆listBlock t)
      (fun t f hf through => through.trans (mem_powersetCard.mp hf).1)
    have t : ((univ.filter (fun t : UnitIndex L => C⊆listBlock t)).card:ℝ)≤p := ticks C small
    have x : ((X.filter (C⊆·)).card:ℝ)≤p := xdeg C small
    have numerical := charge_arithmetic (p:=p) (w:=copyWidth q r) s (by
      apply le_trans _ t;apply Nat.cast_le.mpr;apply le_of_eq
      with_reducible exact PredicateTransport.univ_filter_card (fun _=>Iff.rfl)) (by
      apply le_trans _ x;apply Nat.cast_le.mpr;apply le_of_eq
      with_reducible exact PredicateTransport.filter_card (fun _=>Iff.rfl))
    rw [mul_assoc]
    apply le_trans _ numerical
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply le_of_eq
    with_reducible exact PredicateTransport.univ_filter_card (fun _=>Iff.rfl)
  · intro Y sub bal
    obtain ⟨P,M,eq⟩ := choice_counts X xr L fills Y sub bal
    obtain ⟨U,uu⟩ := choose P M Y sub (fun f=> by
      refine Eq.trans ?_ ((eq f).trans ?_)
      · with_reducible exact PredicateTransport.filter_card (fun _=>Iff.rfl)
      · apply congrArg₂ Nat.add
        · with_reducible exact PredicateTransport.filter_card (fun _=>Iff.rfl)
        · exact PredicateTransport.ite_nat 1 0)
    refine ⟨U,fun a=>?_⟩
    refine Eq.trans ?_ ((uu a).trans ?_)
    · with_reducible exact PredicateTransport.filter_card (fun _=>Iff.rfl)
    · exact PredicateTransport.ite_nat 0 1

end DesignThresholds.PartiteList
