module

public import DesignThresholds.ArmUnion

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! The complete physical union has maximum face degree below n^(1/3)
except with superpolynomially small probability. -/
noncomputable section
open Filter Topology Classical
namespace DesignThresholds.ArmLists

theorem degree_scalar (b d M r : ℕ) {A C R : ℝ} (a1 : 1 ≤ A) (cp : 0 ≤ C) (rp : 0 ≤ R) :
    ∀ᶠ n : ℕ in atTop, A*(n:ℝ)^r * Real.exp ((Real.exp 1-1)*(b*C+d*M*listCount n)-(n:ℝ)^(1/3:ℝ))
      ≤ (n:ℝ)^(-R) := by
  let K := Real.log A + r + R + (Real.exp 1-1)*(b*C+2*d*M)+1
  have ep := sub_nonneg.mpr (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1))
  have la := Real.log_nonneg a1
  have kp : 0 < K := by dsimp [K]; positivity
  have little := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/3)).bound (inv_pos.mpr kp)
  have tend := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually little,tend.eventually_ge_atTop 1,
      eventually_ge_atTop (1:ℕ)] with n little big hn
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have np := zero_lt_one.trans_le n1
  change 1 ≤ Real.log n at big
  have logp := zero_le_one.trans big
  simp only [Real.norm_eq_abs,abs_of_nonneg logp,abs_of_nonneg (Real.rpow_nonneg np.le _)] at little
  have budget : K*Real.log n ≤ (n:ℝ)^(1/3:ℝ) := by
    simpa only [← mul_assoc,mul_inv_cancel₀ kp.ne',one_mul] using mul_le_mul_of_nonneg_left little kp.le
  have sqrtle : Real.sqrt (Real.log n) ≤ Real.log n :=
    Real.sqrt_le_iff.mpr ⟨logp,by nlinarith only [mul_le_mul_of_nonneg_right big logp]⟩
  have lists : (listCount n:ℝ) ≤ 2*Real.log n := by
    have ceiling := Nat.ceil_lt_add_one (Real.sqrt_nonneg (Real.log n))
    change (listCount n:ℝ) < _ at ceiling
    linarith only [ceiling,sqrtle,big]
  have bound : (b:ℝ)*C+(d:ℝ)*M*listCount n ≤ ((b:ℝ)*C+2*d*M)*Real.log n := by
    linarith only [mul_le_mul_of_nonneg_left lists (show 0 ≤ (d:ℝ)*M by positivity),
      mul_le_mul_of_nonneg_left big (show 0 ≤ (b:ℝ)*C by positivity)]
  rw [← Real.exp_log (zero_lt_one.trans_le a1),← Real.rpow_natCast (n := r),Real.rpow_def_of_pos np (r:ℝ),
    Real.rpow_def_of_pos np (-R),← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  dsimp [K] at budget
  linarith only [budget,mul_le_mul_of_nonneg_left big la,mul_le_mul_of_nonneg_left bound ep,logp]

namespace Installation

/-- All parameters and the order threshold can be fixed before the physical
host, tagged role samples, roots and switch-update policy. -/
theorem degree_superpoly (b d M r s : ℕ) (hs : 0 < s) {A C R : ℝ} (a1 : 1 ≤ A)
    (cp : 0 ≤ C) (rp : 0 ≤ R) :
    ∀ᶠ n : ℕ in atTop, ∀ {I B X S R₀ : Type*} [DecidableEq I] [DecidableEq B] [DecidableEq R₀]
      (D : Installation I B X S) (roles : Finset (R₀ × B)) (ids : Finset R₀)
      (T : Finset B) (bd : B → Finset I) (faces : Finset I) (star : I → Finset B),
      ids.card ≤ b → (faces.card:ℝ) ≤ A*(n:ℝ)^r →
      (∀ e ∈ roles, e.1 ∈ ids ∧ e.2 ∈ T) → (∀ e ∈ D.host, e.1 ∈ bd e.2 ∧ e.2 ∈ T) →
      (∀ t ∈ T, (bd t).card ≤ d) → (∀ f ∈ faces, (star f).card ≤ n^s) →
      VariableBernoulli.prob (D.sources roles M (listCount n)) (sourceRate (C/(n:ℝ)^s) ((n:ℝ)^s)⁻¹)
        (fun H => ∃ f ∈ faces, (n:ℝ)^(1/3:ℝ) ≤ (((H.image physical)∩star f).card:ℝ)) ≤ (n:ℝ)^(-R) := by
  filter_upwards [degree_scalar b d M r a1 cp rp,eventually_ge_atTop (1:ℕ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop C] with n result hn hc
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have np := zero_lt_one.trans_le n1
  have Np := pow_pos np s
  have bound : (n:ℝ) ≤ (n:ℝ)^s := by
    simpa only [pow_one] using pow_le_pow_right₀ n1 (show 1 ≤ s by omega)
  have cap := (div_le_one Np).mpr (hc.trans bound)
  have cap' := (inv_le_one₀ Np).mpr (n1.trans bound)
  intro I B X S R₀ _ _ _ D roles ids T bd faces star rb fc ri ai width stars
  apply (D.full_degree roles ids T bd faces star M (listCount n) d n s (div_nonneg cp Np.le) cap
    (inv_nonneg.mpr Np.le) cap' ri ai width stars).trans
  apply le_trans _ result
  apply mul_le_mul fc _ (Real.exp_pos _).le (by positivity)
  apply Real.exp_le_exp.mpr
  gcongr
  · exact sub_nonneg.mpr (Real.one_le_exp (by norm_num))
  · have eq : (n:ℝ)^s*(ids.card*(C/(n:ℝ)^s)+(d:ℝ)*M*listCount n*((n:ℝ)^s)⁻¹) =
        ids.card*C+d*M*listCount n := by field_simp
    rw [eq]
    gcongr

private theorem degree_projection {E V : Type*} [DecidableEq E] [DecidableEq V] (Q : Finset E)
    (T F : Finset (Finset V)) (π : E → Finset V) (w : E → ℝ) (inside : ∀ e ∈ Q, π e ∈ T) (z : ℝ) :
    VariableBernoulli.prob Q w (fun H => ∃ f ∈ F, z ≤ (degree (H.image π) f:ℝ)) =
      VariableBernoulli.prob Q w (fun H => ∃ f ∈ F, z ≤ (((H.image π) ∩ star T f).card:ℝ)) := by
  unfold VariableBernoulli.prob
  apply Finset.sum_congr rfl
  intro H hH
  have inT : H.image π ⊆ T := Finset.image_subset_iff.mpr fun e he => inside e (Finset.mem_powerset.mp hH he)
  have eq (f) : H.image π ∩ star T f = (H.image π).filter (f ⊆ ·) := by
    ext t
    simp only [Finset.mem_inter,star,Finset.mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,inT h.1,h.2⟩⟩
  simp only [eq,degree]
  split_ifs <;> rfl

/-- The physical statement with the project's ordinary degree, including all
possible full-host q-blocks and every r-face. -/
theorem ordinary_degrees (b M r q : ℕ) (rq : r < q) {C R : ℝ} (cp : 0 ≤ C) (rp : 0 ≤ R) :
    ∀ᶠ n : ℕ in atTop, ∀ {X S R₀ : Type*} [DecidableEq R₀]
      (D : Installation (Finset (Fin n)) (Finset (Fin n)) X S)
      (roles : Finset (R₀ × Finset (Fin n))) (ids : Finset R₀), ids.card ≤ b →
      (∀ e ∈ roles, e.1∈ids ∧ e.2∈ordinary n q) →
      (∀ e ∈ D.host, e.1 ∈ e.2.powersetCard r ∧ e.2∈ordinary n q) →
      VariableBernoulli.prob (D.sources roles M (listCount n))
        (sourceRate (C/(n:ℝ)^(q-r)) ((n:ℝ)^(q-r))⁻¹) (fun H => ∃ f ∈ ordinary n r,
          (n:ℝ)^(1/3:ℝ) ≤ (degree (H.image physical) f:ℝ)) ≤ (n:ℝ)^(-R) := by
  filter_upwards [degree_superpoly b (q.choose r) M r (q-r) (by omega) (a1 := le_rfl (a:= (1:ℝ))) cp rp] with n run
  intro X S R₀ _ D roles ids rb ri ai
  let T := ordinary n q
  let F := ordinary n r
  have bound := run D roles ids T (Finset.powersetCard r) F (star T) rb (by
    rw [one_mul]
    exact_mod_cast (card_ordinary n r ▸ Nat.choose_le_pow n r : (ordinary n r).card ≤ n^r)) ri ai
    (fun t ht => by rw [Finset.card_powersetCard,mem_ordinary.mp ht]) (by
      intro f hf
      have rank := mem_ordinary.mp hf
      rw [card_ordinary_star f (rank ▸ rq.le),rank]
      exact (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left (Nat.sub_le ..) _))
  apply le_trans _ bound
  convert (degree_projection (D.sources roles M (listCount n)) T F physical _
    (D.source_inside roles M _ T (fun _ h => (ri _ h).2) (fun _ h => (ai _ h).2)) _).le using 1

/-- The same full-union estimate on q labelled parts of size n. -/
theorem partite_degrees (b M r q : ℕ) (rq : r < q) {C R : ℝ} (cp : 0 ≤ C) (rp : 0 ≤ R) :
    ∀ᶠ n : ℕ in atTop, ∀ {X S R₀ : Type*} [DecidableEq R₀]
      (D : Installation (Finset (Fin q × Fin n)) (Finset (Fin q × Fin n)) X S)
      (roles : Finset (R₀ × Finset (Fin q × Fin n))) (ids : Finset R₀), ids.card ≤ b →
      (∀ e ∈ roles, e.1∈ids ∧ e.2∈partite q n q) →
      (∀ e ∈ D.host, e.1 ∈ e.2.powersetCard r ∧ e.2∈partite q n q) →
      VariableBernoulli.prob (D.sources roles M (listCount n))
        (sourceRate (C/(n:ℝ)^(q-r)) ((n:ℝ)^(q-r))⁻¹) (fun H => ∃ f ∈ partite q n r,
          (n:ℝ)^(1/3:ℝ) ≤ (degree (H.image physical) f:ℝ)) ≤ (n:ℝ)^(-R) := by
  have pos : (1:ℝ) ≤ q.choose r := by exact_mod_cast Nat.choose_pos rq.le
  filter_upwards [degree_superpoly b (q.choose r) M r (q-r) (by omega) pos cp rp] with n run
  intro X S R₀ _ D roles ids rb ri ai
  let T := partite q n q
  let F := partite q n r
  have bound := run D roles ids T (Finset.powersetCard r) F (star T) rb (by
    dsimp [F]
    rw [card_partite]; push_cast; rfl) ri ai
    (fun t ht => by rw [Finset.card_powersetCard,(mem_partite.mp ht).1])
    (fun f hf => (card_partite_face_star hf).le)
  apply le_trans _ bound
  convert (degree_projection (D.sources roles M (listCount n)) T F physical _
    (D.source_inside roles M _ T (fun _ h => (ri _ h).2) (fun _ h => (ai _ h).2)) _).le using 1
  congr

end Installation
end DesignThresholds.ArmLists
