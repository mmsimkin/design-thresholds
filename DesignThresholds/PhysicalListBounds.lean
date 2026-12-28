module

public import DesignThresholds.ListCollapse
public import DesignThresholds.FillingChoices
public import DesignThresholds.PartitePlacementPlan

@[expose] public section

/-! Physical source counts in the signed-list construction. Repeated blocks
are counted by their distinct occurrence indices at every rank. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset Switch
open scoped Classical
variable {q n : ℕ} [NeZero n]
local notation "Face" => Finset (Fin q × Fin n)

theorem physical_capacity_ridge (s : ℕ) (X : Finset Face) {M : ℝ}
    (cap : ∀ T∈partite q n s,(degree X T:ℝ)≤M) : RidgeCap s (faceCapacity X) M := by
  intro I S sub _ rank u
  change ((marginal sub (fun v => if cell I v∈X then 1 else 0) u:ℕ):ℝ) ≤ _
  rw [physical_marginal sub (fun e => if e∈X then (1:ℕ) else 0) u,sum_boole]
  have inc : (Bulk.Partite.typedPool I (cell S u)).filter (·∈X) ⊆ X.filter (cell S u ⊆ ·) := by
    intro e he;obtain ⟨pool,here⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨here,(mem_filter.mp pool).2⟩
  exact (Nat.cast_le.mpr (card_le_card inc)).trans
    (cap _ (rank ▸ Bulk.Partite.graph_legal S (full S u)))

theorem physical_occurrences (L : (Fin q→Fin n)→ℕ) (S : Finset (Fin q)) (u : S→Fin n) :
    (univ.filter (fun t : UnitIndex L => cell S u ⊆ listBlock t)).card = project S L u := by
  have eq : univ.filter (fun t : UnitIndex L => cell S u ⊆ listBlock t) =
      univ.filter (fun t : UnitIndex L => (fun j : S => t.1 j)=u) := by ext t;simp only [mem_filter,mem_univ,true_and,through_cell]
  rw [eq]
  convert unit_count L (fun b => (fun j : S => b j)=u) using 1
  · congr 1;ext t;simp
  · exact sum_congr (by ext b;simp) (fun _ _ => rfl)

theorem occurrence_rank (s : ℕ) (L : (Fin q→Fin n)→ℕ) {M : ℝ} (pos : 0≤M)
    (cap : ListDegree s L M) (T : Face) (rank : T.card=s) :
    ((univ.filter (fun t : UnitIndex L => T⊆listBlock t)).card:ℝ) ≤ M := by
  by_cases existsOne : (univ.filter (fun t : UnitIndex L => T⊆listBlock t)).Nonempty
  · obtain ⟨t,yes⟩ := existsOne
    have inside := (mem_filter.mp yes).2
    have ht : listBlock t ∈ partite q n q := by simp [listBlock,graph_card,graph_parts]
    have legal := Bulk.Partite.downward ht inside
    let I := T.image Prod.fst
    obtain ⟨u,eq⟩ := cell_exists T legal I rfl
    rw [←eq,physical_occurrences]
    exact cap I ((mem_partite.mp legal).2.trans rank) _
  · rw [not_nonempty_iff_eq_empty.mp existsOne,card_empty,Nat.cast_zero]; exact pos

theorem occurrence_below_ridge (h : ℕ) (qp : 0<q) (room : h≤q)
    (L : (Fin q→Fin n)→ℕ) {a : ℝ} (nn : 0≤a) (ridge : ListDegree h L (a*n))
    (C : Face) (small : C.card≤h) :
    ((univ.filter (fun t : UnitIndex L => C⊆listBlock t)).card:ℝ) ≤
      (q:ℝ)^h*a*(n:ℝ)^(h+1-C.card) := by
  have bound := Template.occurrences_through (univ : Finset (UnitIndex L)) listBlock C small
    (fun t _ => by simpa [listBlock,graph_card] using room)
    (fun T sz _ => occurrence_rank h L (mul_nonneg nn (Nat.cast_nonneg _)) ridge T sz)
  simp only [Fintype.card_prod,Fintype.card_fin] at bound
  have comb := (Nat.choose_le_pow (q*n-C.card) (h-C.card)).trans (Nat.pow_le_pow_left (Nat.sub_le ..) _)
  have up : (((q*n-C.card).choose (h-C.card):ℕ):ℝ) ≤ ((q:ℝ)*n)^(h-C.card) := by exact_mod_cast comb
  rw [mul_pow] at up
  apply bound.trans ((mul_le_mul_of_nonneg_right up (mul_nonneg nn (Nat.cast_nonneg n))).trans _)
  rw [show h+1-C.card=(h-C.card)+1 by omega,pow_succ]
  have incr := pow_le_pow_right₀ (a := (q:ℝ)) (by exact_mod_cast qp) (Nat.sub_le h C.card)
  have sign := mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) (h-C.card)) nn) (Nat.cast_nonneg n)
  nlinarith only [mul_le_mul_of_nonneg_right incr sign]

end DesignThresholds.PartiteList
