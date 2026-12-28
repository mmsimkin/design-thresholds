module

public import DesignThresholds.EmptyBudget
public import DesignThresholds.PartiteClosingArchive

@[expose] public section

/-! Finite normalized bounds preventing an empty-set deletion at every
prefix, including the prefix at which such a deletion would first be tried. -/
noncomputable section
namespace DesignThresholds.ReservePattern.PartiteDamage.Archive
open Finset Cascade
open scoped Classical
variable {n q h : ℕ} {D : PartiteDamage q h n} {κ χ η : ℝ}

open OrdinaryDamage.Archive (lowSum)

/-- The initial exceptional contribution at every level is at most q 2^q ζ n^j,
including zero at the empty level. -/
theorem initial_level_count {n q r lam j : ℕ} {ζ : ℝ} (non : 0≤ζ)
    {O : Set (Finset (Fin q × Fin n))} {m : Finset (Fin q × Fin n)→ℕ} {Z : Finset (Finset (Fin q × Fin n))}
    (data : Robust.Instance (partite q n) (Robust.partClasses q n) q r lam n ζ O m Z) :
    (((initialHoles (partite q n) O r).filter (fun S => S.card=j)).card:ℝ)≤(q*2^q*ζ)*(n:ℝ)^j := by
  let R := initialHoles (partite q n) O r
  let atRank := R.filter (fun S => S.card=j)
  cases j with
  | zero =>
    have eq : atRank=∅ := eq_empty_iff_forall_notMem.mpr (by
      intro S hs
      obtain ⟨mem,sz⟩ := mem_filter.mp hs
      rw [card_eq_zero.mp sz] at mem
      exact (mem_filter.mp mem).2.2.2.1 data.empty_good)
    change (atRank.card:ℝ)≤_
    simp only [eq,card_empty,Nat.cast_zero,pow_zero,mul_one]; positivity
  | succ j =>
    let children (T : Finset (Fin q × Fin n)) := R.filter (fun S => S.card=T.card+1 ∧ T⊆S)
    have sub : atRank⊆(partite q n j).biUnion children := by
      intro S hs
      obtain ⟨mem,sz⟩ := mem_filter.mp hs
      obtain ⟨T,part,sized⟩ := exists_subset_card_eq (s:=S) (show j≤S.card by omega)
      have legal := (mem_filter.mp mem).2.2.1
      have below := Bulk.Partite.downward legal part
      rw [sized] at below
      exact mem_biUnion.mpr ⟨T,below,mem_filter.mpr ⟨mem,by omega,part⟩⟩
    have cnt := Nat.cast_le (α:=ℝ).mpr ((card_le_card sub).trans (card_biUnion_le ..))
    rw [Nat.cast_sum] at cnt
    have one (T : Finset (Fin q × Fin n)) : ((children T).card:ℝ)≤q*(ζ*n) :=
      Bulk.Partite.holes_load data non T
    apply cnt.trans ((sum_le_sum (fun T _ => one T)).trans _)
    rw [sum_const,nsmul_eq_mul,card_partite,Nat.cast_mul,Nat.cast_pow,pow_succ]
    have le : (q.choose j:ℝ)≤(2:ℝ)^q := by exact_mod_cast Nat.choose_le_two_pow q j
    calc _ ≤ ((2:ℝ)^q*(n:ℝ)^j)*(q*(ζ*n)) := by gcongr
         _ = _ := by ring

/-- A deterministic prefix bound in the constants actually present in
the cascade. The first three hypotheses are, respectively, the counts of
initial holes, overloaded sets, and historical damage ridges. -/
theorem empty_excluded {init R T : Finset (Finset (Fin q × Fin n))} {over : Finset (Fin q × Fin n)→Prop}
    (a : Archive D κ χ η init R T over) (np : 0<n) (kp : 0<κ) (cp : 0<χ)
    {ζ heavy ξ top : ℝ} (xp : 0≤ξ)
    (holes : ∀ j≤h, ((init.filter (fun S => S.card=j)).card:ℝ)≤ζ*(n:ℝ)^j)
    (overload : ∀ j≤h, ((((univ : Finset (Fin q × Fin n)).powersetCard j).filter over).card:ℝ)≤heavy*(n:ℝ)^j)
    (damage : (((a.events.map Observation.ridge).toFinset).card:ℝ)≤ξ*(n:ℝ)^h)
    (ret : (T.card:ℝ)≤top*(n:ℝ)^(h+1))
    (budget : lowSum h κ*(ζ+heavy+ξ)+(h+1).factorial/(κ^h*χ)*top<1) :
    ∅∉R := by
  let ex := exceptions init over a.events
  have count (j) (jh:j≤h) : ((ex j).card:ℝ)≤(ζ+heavy+ξ)*(n:ℝ)^j := by
    let atJ (F : Finset (Finset (Fin q × Fin n))) := F.filter (fun S => S.card=j)
    let HV := ((univ : Finset (Fin q × Fin n)).powersetCard j).filter over
    let dm := (a.events.map Observation.ridge).toFinset
    have dmCap : ((atJ dm).card:ℝ)≤ξ*(n:ℝ)^j := by
      by_cases same : j=h
      · subst j
        exact (Nat.cast_le.mpr (card_le_card (filter_subset ..))).trans damage
      have nil : atJ dm=∅ := eq_empty_iff_forall_notMem.mpr (by
        intro S hs
        obtain ⟨mem,sz⟩ := mem_filter.mp hs
        obtain ⟨o,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
        exact same (sz.symm.trans o.rank))
      rw [nil,card_empty,Nat.cast_zero]
      positivity
    have raw : (ex j).card≤((atJ init).card+HV.card)+(atJ dm).card := by
      change ((init∪HV∪dm).filter _).card≤_
      rw [filter_union,filter_union]
      exact (card_union_le ..).trans (Nat.add_le_add_right ((card_union_le ..).trans
        (Nat.add_le_add_left (card_le_card (filter_subset ..)) _)) _)
    have c := Nat.cast_le (α:=ℝ).mpr raw
    push_cast at c
    linarith only [c,dmCap,holes j jh,overload j jh]
  let Q := levels h R T
  have npos : 0<(n:ℝ) := Nat.cast_pos.mpr np
  have each (j) (hj : j∈range (h+1)) :
      (j.factorial:ℝ)/κ^j*(ex j).card/(n:ℝ)^j≤(j.factorial:ℝ)/κ^j*(ζ+heavy+ξ) := by
    rw [div_le_iff₀ (pow_pos npos j),mul_assoc]
    exact mul_le_mul_of_nonneg_left (count j (by simpa using hj)) (by positivity)
  have topBound : ((h+1).factorial:ℝ)/(κ^h*χ)*(Q (h+1)).card/(n:ℝ)^(h+1)≤(h+1).factorial/(κ^h*χ)*top := by
    rw [div_le_iff₀ (pow_pos npos _),mul_assoc]
    simpa only [Q,levels,eq_self,ite_true] using mul_le_mul_of_nonneg_left ret
      (show 0≤((h+1).factorial:ℝ)/(κ^h*χ) by positivity)
  have all := cascade_two_thresholds a.cascade npos kp cp
  have sum := sum_le_sum each
  rw [←sum_mul] at sum
  have small := (all.trans (add_le_add sum topBound)).trans_lt budget
  intro hit
  have at0 : ∅∈Q 0 := by simpa only [Q,levels,show ¬0=h+1 by omega,ite_false,mem_filter,card_empty,and_true] using hit
  have positive : (1:ℝ)≤(Q 0).card := by exact_mod_cast (card_pos.mpr ⟨_,at0⟩)
  exact (not_lt_of_ge positive) small

end DesignThresholds.ReservePattern.PartiteDamage.Archive
