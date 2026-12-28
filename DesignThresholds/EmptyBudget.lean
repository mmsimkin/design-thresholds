module

public import DesignThresholds.ClosingArchive

@[expose] public section

/-! Finite normalized bounds preventing an empty-set deletion at every
prefix, including the prefix at which such a deletion would first be tried. -/
noncomputable section
namespace DesignThresholds.ReservePattern.OrdinaryDamage.Archive
open Finset Cascade
open scoped Classical
variable {n q h : ℕ} {D : OrdinaryDamage q h n} {κ χ η : ℝ}

def lowSum (h : ℕ) (κ : ℝ) := ∑ j∈range (h+1),(j.factorial:ℝ)/κ^j

/-- Independent scalar tolerances for the lower and retirement contributions.
In particular the tolerable lower contribution is chosen before χ. -/
theorem scalars (h : ℕ) {κ : ℝ} (kp : 0<κ) :
    ∃ low > (0:ℝ), ∀ χ > (0:ℝ), ∃ top > (0:ℝ),
      lowSum h κ*low + (h+1).factorial/(κ^h*χ)*top < 1 := by
  let B := lowSum h κ
  have bn : 0≤B := sum_nonneg (fun _ _ => div_nonneg (Nat.cast_nonneg _) (pow_nonneg kp.le _))
  let low := 1/(4*(B+1))
  have lp : 0<low := by dsimp only [low];positivity
  have bl : B*low≤1/4 := by
    dsimp only [low]
    rw [mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  refine ⟨low,lp,?_⟩
  intro χ cp
  let A : ℝ := (h+1).factorial/(κ^h*χ)
  have apos : 0<A := by dsimp [A]; positivity
  refine ⟨1/(4*A),by positivity,?_⟩
  have paid : A*(1/(4*A))=1/4 := by field_simp
  change B*low + A*(1/(4*A))<1
  linarith

/-- A deterministic prefix bound in the constants actually present in
the cascade. The first three hypotheses are, respectively, the counts of
initial holes, overloaded sets, and historical damage ridges. -/
theorem empty_excluded {init R T : Finset (LowerSet n)} {over : LowerSet n→Prop}
    (a : Archive D κ χ η init R T over) (np : 0<n) (kp : 0<κ) (cp : 0<χ)
    {ζ heavy ξ top : ℝ} (xp : 0≤ξ)
    (holes : ∀ j≤h, ((init.filter (fun S => S.card=j)).card:ℝ)≤ζ*(n:ℝ)^j)
    (overload : ∀ j≤h, (((ordinary n j).filter over).card:ℝ)≤heavy*(n:ℝ)^j)
    (damage : (((a.events.map Observation.ridge).toFinset).card:ℝ)≤ξ*(n:ℝ)^h)
    (ret : (T.card:ℝ)≤top*(n:ℝ)^(h+1))
    (budget : lowSum h κ*(ζ+heavy+ξ)+(h+1).factorial/(κ^h*χ)*top<1) :
    ∅∉R := by
  let ex := exceptions init over a.events
  have count (j) (jh:j≤h) : ((ex j).card:ℝ)≤(ζ+heavy+ξ)*(n:ℝ)^j := by
    let atJ (F : Finset (LowerSet n)) := F.filter (fun S => S.card=j)
    let HV := (ordinary n j).filter over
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
    simpa only [Q,levels,ite_true] using mul_le_mul_of_nonneg_left ret
      (show 0≤((h+1).factorial:ℝ)/(κ^h*χ) by positivity)
  have all := cascade_two_thresholds a.cascade npos kp cp
  have sum := sum_le_sum each
  rw [←sum_mul] at sum
  have small := (all.trans (add_le_add sum topBound)).trans_lt budget
  intro hit
  have at0 : ∅∈Q 0 := by simpa only [Q,levels,show ¬0=h+1 by omega,if_false,mem_filter,card_empty,and_true] using hit
  have positive : (1:ℝ)≤(Q 0).card := by exact_mod_cast (card_pos.mpr ⟨_,at0⟩)
  exact (not_lt_of_ge positive) small

end DesignThresholds.ReservePattern.OrdinaryDamage.Archive
