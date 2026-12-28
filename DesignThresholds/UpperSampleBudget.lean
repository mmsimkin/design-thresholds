module

public import DesignThresholds.ArmUnion
public import DesignThresholds.BulkRates

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Physical stochastic comparison for the final upper-threshold sample
in §8, with the complete main sample included once. -/
noncomputable section
open Filter Classical
namespace DesignThresholds.ArmLists
open VariableBernoulli

theorem scale_small {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (listCount n:ℝ) ≤ (Bulk.bulkScale n:ℝ) ∧ (Bulk.bulkScale n:ℝ) ≤ ε*Real.log n := by
  let x := fun n : ℕ => Real.log n
  have tx : Tendsto x atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have tw := Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tx)
  filter_upwards [Bulk.scale_bounds,tx.eventually_ge_atTop (2/ε),tw.eventually_ge_atTop (2/ε)] with n arms hx hw
  refine ⟨Nat.cast_le.mpr (Nat.ceil_le.mpr arms.1),?_⟩
  let y := Real.sqrt (Real.log (x n))
  change 2/ε ≤ y at hw
  have yp : 0 < y := (by positivity : 0 < 2/ε).trans_le hw
  have xp : 0 < x n := (by positivity : 0 < 2/ε).trans_le hx
  have near := (Nat.ceil_lt_add_one (div_nonneg xp.le yp.le)).le
  change (Bulk.bulkScale n:ℝ) ≤ x n/y+1 at near
  have half : x n/y ≤ ε/2*x n := by
    apply (div_le_iff₀ yp).mpr
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ ep).mp hw) xp.le]
  have big := (div_le_iff₀ ep).mp hx
  change (Bulk.bulkScale n:ℝ) ≤ ε*x n
  linarith only [near,half,big]

/-- Fixed role, arm and auxiliary overheads fit the unused logarithmic slack.
The prefactor is s! in the ordinary host and 1 in the partite host. -/
theorem total_rate (s b d M : ℕ) {c slack C₀ C : ℝ} (hc : 0<c) (hs : 0<slack)
    (c₀ : 0 ≤ C₀) (cp : 0 ≤ C) (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, rate s n c x + b*(C₀/(n:ℝ)^s)+d*M*listCount n*((n:ℝ)^s)⁻¹+
      Bulk.Ordinary.auxiliaryRate s n C ≤ rate s n c (x+slack) := by
  let K := b*C₀+d*M+C+1
  have kp : 0 < K := by dsimp [K]; positivity
  have δ : 0 < c*slack/K := by positivity
  filter_upwards [scale_small δ,Bulk.tendsto_bulkScale.eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℕ)] with n h big hn
  have np : 0 < (n:ℝ)^s := pow_pos (by exact_mod_cast (show 0 < n by omega)) _
  let D := (Bulk.bulkScale n:ℝ)
  have lc := h.1
  have c1 := mul_le_mul_of_nonneg_left big (show 0 ≤ (b:ℝ)*C₀ by positivity)
  have c2 := mul_le_mul_of_nonneg_left lc (show 0 ≤ (d:ℝ)*M by positivity)
  have c3 := mul_le_mul_of_nonneg_left h.2 kp.le
  have paid : (b:ℝ)*C₀ + (d:ℝ)*M*listCount n + C*D ≤ c*slack*Real.log n := by
    have eq : K*(c*slack/K*Real.log n) = c*slack*Real.log n := by field_simp
    rw [eq] at c3
    dsimp [K] at c3; dsimp [D]
    linarith only [c1,c2,c3,big]
  unfold rate Bulk.Ordinary.auxiliaryRate
  apply le_of_mul_le_mul_right (a := (n:ℝ)^s) _ np
  field_simp
  linarith only [paid]

namespace Installation
variable {I B X S R : Type*} [DecidableEq I] [DecidableEq B] [DecidableEq R]

/-- All physical bits used in the budget. The last two summands are single
main and auxiliary bits for each block in T. -/
def allSources (D : Installation I B X S) (roles : Finset (R × B)) (M L : ℕ) (T : Finset B) :=
  (D.sources roles M L).disjSum (T.disjSum T)

def allPhysical : ((R × B) ⊕ Bit I B) ⊕ (B ⊕ B) → B := Sum.elim physical (Sum.elim id id)

def allRates (pRole pArm pMain pAux : ℝ) : ((R × B) ⊕ Bit I B) ⊕ (B ⊕ B) → ℝ :=
  Sum.elim (sourceRate pRole pArm) (Sum.elim (fun _ => pMain) (fun _ => pAux))

/-- Factor two blocks of coordinates with different rates inside each block. -/
private theorem expect_tagged_pair {J K : Type*} [DecidableEq J] [DecidableEq K]
    (A : Finset J) (B : Finset K) (u : J → ℝ) (v : K → ℝ) (g : Finset (J ⊕ K) → ℝ) :
    VariableBernoulli.expect (A.disjSum B) (Sum.elim u v) g = VariableBernoulli.expect A u
      (fun H => VariableBernoulli.expect B v (fun F => g (H.disjSum F))) := by
  have ins (i : J) (A : Finset J) (B : Finset K) : (insert i A).disjSum B = insert (.inl i) (A.disjSum B) := by
    ext (e | e) <;> simp
  induction A using Finset.induction_on generalizing g with
  | empty =>
    simp only [Finset.empty_disjSum]
    have empty (g : Finset J → ℝ) : VariableBernoulli.expect ∅ u g = g ∅ := by simp [VariableBernoulli.expect,VariableBernoulli.weight]
    rw [empty]
    simp only [Finset.empty_disjSum]
    induction B using Finset.induction_on generalizing g with
    | empty => simp [VariableBernoulli.expect,VariableBernoulli.weight]
    | @insert b B fresh ih =>
      rw [Finset.map_insert,VariableBernoulli.expect_insert (by simpa using fresh),VariableBernoulli.expect_insert fresh,ih,ih]
      simp [Finset.map_insert]
  | @insert i A fresh ih =>
    rw [ins,VariableBernoulli.expect_insert (by simpa using fresh),VariableBernoulli.expect_insert fresh,ih,ih]
    simp [ins]

/-- The full source law in physical_comparison is precisely the product of
the four original independent experiments. The statistic can depend on the
history of all four draws. -/
theorem independent_sources (D : Installation I B X S) (roles : Finset (R × B)) (M L : ℕ) (T : Finset B)
    (pRole pArm pMain pAux : ℝ) (g : Finset (((R × B) ⊕ Bit I B) ⊕ (B ⊕ B)) → ℝ) :
    VariableBernoulli.expect (D.allSources roles M L T) (allRates pRole pArm pMain pAux) g =
      Bernoulli.expect roles pRole (fun H => Bernoulli.expect (D.unread M L (fun _ => 0)) pArm (fun F =>
        Bernoulli.expect T pMain (fun A => Bernoulli.expect T pAux (fun K => g ((H.disjSum F).disjSum (A.disjSum K)))))) := by
  rw [allSources,allRates,expect_tagged_pair]
  simp_rw [independent_arrays T T pMain pAux]
  exact independent_arrays roles (D.unread M L (fun _ => 0)) pRole pArm _

/-- Every increasing physical event has probability at least as large in
the comparison sample, simultaneously accounting for all pre-generated rows
and the single complete main and auxiliary samples. -/
theorem physical_comparison (D : Installation I B X S) (roles : Finset (R × B)) (ids : Finset R)
    (T : Finset B) (bd : B → Finset I) (M L d : ℕ) {pRole pArm pMain pAux p : ℝ}
    (pr : 0 ≤ pRole ∧ pRole ≤ 1) (pa : 0 ≤ pArm ∧ pArm ≤ 1)
    (pm : 0 ≤ pMain ∧ pMain ≤ 1) (px : 0 ≤ pAux ∧ pAux ≤ 1) (hi : p ≤ 1)
    (ri : ∀ e∈roles, e.1∈ids ∧ e.2∈T) (ai : ∀ e∈D.host, e.1∈bd e.2 ∧ e.2∈T)
    (width : ∀ b∈T, (bd b).card ≤ d) (budget : pMain+ids.card*pRole+d*M*L*pArm+pAux ≤ p)
    (event : Finset B → Prop) (mono : ∀ H K, H ⊆ K → event H → event K) :
    VariableBernoulli.prob (D.allSources roles M L T) (allRates pRole pArm pMain pAux)
      (fun H => event (H.image allPhysical)) ≤ Bernoulli.prob T p event := by
  let Z := D.allSources roles M L T
  let w := allRates (R := R) (I := I) (B := B) pRole pArm pMain pAux
  have inside : ∀ e∈Z, allPhysical e ∈ T := by
    rintro (e | (b | b)) h
    · exact D.source_inside roles M L T (fun _ h => (ri _ h).2) (fun _ h => (ai _ h).2) e (Finset.inl_mem_disjSum.mp h)
    · exact Finset.inl_mem_disjSum.mp (Finset.inr_mem_disjSum.mp h)
    · exact Finset.inr_mem_disjSum.mp (Finset.inr_mem_disjSum.mp h)
  have lo (e) (_ : e ∈ Z) : 0 ≤ w e := by rcases e with ((a | a) | (a | a)) <;> first | exact pr.1 | exact pa.1 | exact pm.1 | exact px.1
  have top (e) (_ : e ∈ Z) : w e ≤ 1 := by rcases e with ((a | a) | (a | a)) <;> first | exact pr.2 | exact pa.2 | exact pm.2 | exact px.2
  let u := unionRate Z allPhysical w
  have cap (b) (hb : b ∈ T) : u b ≤ p := by
    apply (unionRate_bounds Z allPhysical w lo top b).2.2.trans
    dsimp only [Z,allSources]
    rw [Finset.sum_disjSum,Finset.sum_disjSum]
    dsimp only [allPhysical,w,allRates,Sum.elim_inl,Sum.elim_inr,id_eq]
    rw [Finset.sum_ite_eq' _ _ (fun _ => pMain),Finset.sum_ite_eq' _ _ (fun _ => pAux),ite_eq_left hb,ite_eq_left hb]
    have cost := D.source_sum roles ids bd M L d pr.1 pa.1 (fun _ h => (ri _ h).1)
      (fun _ h => (ai _ h).1) (width b hb)
    linarith only [cost,budget]
  let stat := fun H => @ite ℝ (event H) (Classical.propDecidable _) 1 0
  have monotone : Monotone stat := by
    intro H K h
    by_cases e : event H
    · simp [stat,e,mono H K h e]
    · by_cases k : event K <;> simp [stat,e,k]
  have transfer := expect_physical_union Z T allPhysical inside w stat
  apply transfer.le.trans
  apply (expect_mono_rates T (fun b _ => (unionRate_bounds Z allPhysical w lo top b).1)
    cap (fun _ _ => hi) stat monotone).trans_eq
  rw [← Bernoulli.expect_indicator]
  simp [VariableBernoulli.expect,VariableBernoulli.weight,Bernoulli.expect,Bernoulli.weight,stat]

end Installation
end DesignThresholds.ArmLists
