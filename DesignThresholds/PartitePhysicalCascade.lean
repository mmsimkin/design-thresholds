module

public import DesignThresholds.ClosingOverload
public import DesignThresholds.ClosingConstants
public import DesignThresholds.PartiteEmptyBudget

@[expose] public section

/-! Exclusion of an empty deletion on the actual role history and surviving
reserve, including an archive which has not yet been published as a repair. -/
noncomputable section
namespace DesignThresholds.ReservePattern.PartiteDamage.Archive
open Finset Cascade Switch Shared Template.TopPlacement
open OrdinaryDamage.Archive (lowSum)
open scoped Classical
variable {q h n b lam N : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Zero A]
variable {sw : Switch.Pattern q (h+1) A} {roleHost : Finset (Finset (Fin q × Fin n))} {H : Finset (Role sw × Finset (Fin q × Fin n))}
variable {D₀ C ν σ B ε κ χ η ζ ξ low top φ : ℝ} {p : DynamicPlan q h b}
variable {draw : Prepared univ (powersetCard (h+1)) roleHost H N D₀ ν C} {D : PartiteDamage q h n}

/-- Rank-uniform accounting on the real mask and real damage trials. The
two hypotheses on the normalized costs come from the generation register
and the priority closure's proposed retirement bill. -/
theorem physical_nonempty (s : PhysicalHistory draw n) {O : Set (Finset (Fin q × Fin n))} {m : Finset (Fin q × Fin n)→ℕ}
    {Z R T : Finset (Finset (Fin q × Fin n))} (host : Robust.Instance (partite q n) (Robust.partClasses q n) q (h+1) lam n ζ O m Z)
    (a : Archive D κ χ η (initialHoles (partite q n) O (h+1)) R T (RoleHistory.over_on s σ))
    (rq : h+1≤q) (np : 0<n) (kp : 0<κ) (cp : 0<χ) (xp : 0≤ξ) (zp : 0≤ζ) (zk : q*ζ≤κ) (scale : 1≤κ*n)
    (sp : 0<σ) (bb : 0≤B) (d₀ : 0≤D₀) (vc : 0≤ν) (cc : 0≤C)
    (rank : ∀ t∈roleHost,t.card=q) (slots : (N:ℝ)≤(n:ℝ)^(h+1)) (rate : D₀≤B*(n:ℝ)^(q-(h+1)))
    (defects : D.defects=Robust.defects O (partite q n (h+1)) m lam)
    (good : ¬partiteDamageFailure q h n κ η χ ζ ξ D.ρ D.H)
    (budget : lowSum h κ*low + (h+1).factorial/(κ^h*χ)*top<1)
    {num : ℕ} (visits : s.visits.length≤num)
    (lower : q*2^q*ζ+RoleHistory.price sw C B σ*(ν+num/(n:ℝ)^(h+1))+ξ≤low)
    (upper : (T.card:ℝ)/(n:ℝ)^(h+1)≤top) :
    ∅∉R := by
  have nr : 0<(n:ℝ) := Nat.cast_pos.mpr np
  have paid (S : Finset (Fin q × Fin n)) : extensionLoad (initialHoles (partite q n) O (h+1)) S≤κ*n+1 := by
    have bound := Bulk.Partite.holes_load host zp S
    have adjust := mul_le_mul_of_nonneg_right zk nr.le
    rw [mul_assoc] at adjust
    exact bound.trans (by linarith only [adjust])
  have damage := D.few_ridges a.events R a.ordered a.bounded a.ranks (fun S rk => by
    rw [defects]
    by_cases legal : S∈partite q n h
    · exact host.sparse S (by simpa only [Nat.add_sub_cancel] using legal)
    · have nil : star (Robust.defects O (partite q n (h+1)) m lam) S=∅ := eq_empty_iff_forall_notMem.mpr (by
        intro e he
        obtain ⟨ef,sub⟩ := mem_filter.mp he
        exact legal (by simpa only [rk] using Bulk.Partite.downward (mem_filter.mp ef).1 sub))
      unfold degree
      change ((star _ S).card:ℝ)≤_
      rw [nil,card_empty,Nat.cast_zero];positivity) (fun S =>
      (a.lower.load_bound paid S).trans (by linarith only [scale])) good
  have g := RoleHistory.price_nonneg sw cc bb sp
  apply a.empty_excluded np kp cp xp (fun j _ => initial_level_count zp host)
    (fun j jh => RoleHistory.over_count_on s d₀ cc vc rank slots bb rate sp np rq j (by omega)
      ((univ : Finset (Fin q × Fin n)).powersetCard j) (fun _ hs=>(mem_powersetCard.mp hs).2)) damage.le
    ((div_le_iff₀ (pow_pos nr _)).mp upper)
  have bk : 0≤lowSum h κ := sum_nonneg (fun _ _ => div_nonneg (Nat.cast_nonneg _) (by positivity))
  have visits' := div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ).mpr visits) (pow_nonneg nr.le (h+1))
  apply lt_of_le_of_lt _ budget
  refine add_le_add ?_ le_rfl
  apply mul_le_mul_of_nonneg_left _ bk
  apply le_trans _ lower
  linarith only [mul_le_mul_of_nonneg_left visits' g]

end DesignThresholds.ReservePattern.PartiteDamage.Archive
