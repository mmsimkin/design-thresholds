module

public import DesignThresholds.Shared.GreedyTracking
public import DesignThresholds.Shared.GreedyCount

@[expose] public section

/-! Deterministic degree tracking through the first possible stopping time in §5. -/
noncomputable section
namespace DesignThresholds.Shared.Greedy

private theorem power_error {a b : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hba : b ≤ a)
    (k : ℕ) :
    a^k-b^k ≤ k*(a-b) ∧
    0 ≤ k*a^k/a*(a-b) - (a^k-b^k) ∧
    k*a^k/a*(a-b) - (a^k-b^k) ≤ (k:ℝ)^2*(a-b)^2 := by
  have ht := sub_nonneg.mpr hba
  induction k with
  | zero => simp
  | succ k ih =>
    have dab := sub_nonneg.mpr (pow_le_pow_left₀ hb hba k)
    have rb : b^k ≤ 1 := pow_le_one₀ hb (hba.trans ha')
    have deq : a^(k+1)-b^(k+1) = a*(a^k-b^k)+(a-b)*b^k := by ring
    have req : (k+1:ℝ)*a^(k+1)/a*(a-b)-(a^(k+1)-b^(k+1)) =
        a*(k*a^k/a*(a-b)-(a^k-b^k)) + (a-b)*(a^k-b^k) := by field_simp; ring
    push_cast
    refine ⟨?_,?_,?_⟩
    · rw [deq]
      nlinarith only [mul_le_mul_of_nonneg_right ha' dab, mul_le_mul_of_nonneg_left rb ht,ih.1]
    · rw [req]
      exact add_nonneg (mul_nonneg ha.le ih.2.1) (mul_nonneg ht dab)
    · rw [req]
      nlinarith only [mul_le_mul_of_nonneg_right ha' ih.2.1, ih.2.2,
        mul_le_mul_of_nonneg_left ih.1 ht, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (sq_nonneg (a-b)),
        sq_nonneg (a-b)]

/-- Regular degree curve before time N. -/
def predicted (N k : ℕ) (D : ℝ) (j : ℕ) := D * (((N:ℝ)-j)/N)^k

/-- One-step Euler error for the degree curve with uniform finite error k²D/N². -/
theorem predicted_step {N j : ℕ} (hj : j < N) (k : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    |predicted N k D j - predicted N k D (j+1) - k*predicted N k D j/((N:ℝ)-j)| ≤
      (k:ℝ)^2*D/(N:ℝ)^2 := by
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hj)
  have jle : (j:ℝ)+1 ≤ N := by exact_mod_cast hj
  let a := ((N:ℝ)-j)/N
  let b := ((N:ℝ)-(j+1))/N
  have hjr : (0:ℝ) < (N:ℝ)-j := by linarith
  have ha : 0 < a := div_pos hjr hN
  have ha' : a ≤ 1 := (div_le_one hN).mpr (sub_le_self _ (Nat.cast_nonneg _))
  have hb : 0 ≤ b := div_nonneg (by linarith) hN.le
  have hba : b ≤ a := div_le_div_of_nonneg_right (by linarith) hN.le
  have hdiff : a-b = 1/N := by dsimp [a,b]; ring
  have h := power_error ha ha' hb hba k
  have ratio : k*a^k/a*(a-b) = k*a^k/((N:ℝ)-j) := by rw [hdiff]; dsimp [a]; field_simp
  rw [ratio,hdiff] at h
  have abs' : |D*a^k-D*b^k-k*(D*a^k)/((N:ℝ)-j)| =
      D*(k*a^k/((N:ℝ)-j)-(a^k-b^k)) := by
    have eq : D*a^k-D*b^k-k*(D*a^k)/((N:ℝ)-j) = -(D*(k*a^k/((N:ℝ)-j)-(a^k-b^k))) := by ring
    rw [eq,abs_neg,abs_of_nonneg (mul_nonneg hD h.2.1)]
  simp only [predicted,Nat.cast_add,Nat.cast_one]
  change |D*a^k-D*b^k-k*(D*a^k)/((N:ℝ)-j)| ≤ _
  rw [abs']
  apply (mul_le_mul_of_nonneg_left h.2.2 hD).trans_eq
  ring

/-- At a vertex that survives every previous pick, the sum of degree losses
telescopes to the actual degree difference on the remaining physical host. -/
theorem degree_after_history {E V : Type*} [DecidableEq E] [DecidableEq V]
    (bd : E → Finset V) (H : Finset E) (l : List E) (v : V)
    (live : ∀ e ∈ l, v ∉ bd e) :
    (through bd (remaining bd H l) v).card +
      (l.zipIdx.map fun ej => loss bd (remaining bd H (l.take ej.2)) v ej.1).sum =
        (through bd H v).card := by
  induction l generalizing H with
  | nil => simp [remaining]
  | cons e l ih =>
    have he := loss_add_surviving bd (H := H) (live e List.mem_cons_self)
    have rest := ih (afterPick bd H e) (fun x hx => live x (List.mem_cons_of_mem _ hx))
    rw [List.zipIdx_cons]
    simp only [remaining,List.map_cons,List.take_zero,List.sum_cons]
    rw [List.zipIdx_succ, List.map_map]
    change (through bd (remaining bd (afterPick bd H e) l) v).card +
      (loss bd H v e + (l.zipIdx.map
      (fun ej => loss bd (remaining bd (afterPick bd H e) (l.take ej.2)) v ej.1)).sum) = _
    omega

/-- A cumulative centered-loss bound and the pointwise drift bounds give the
deterministic error recurrence at an individual surviving vertex. -/
theorem trajectory_error {N u k : ℕ} (hN : 0 < N) (hu : u ≤ N)
    {D start finish A z C c : ℝ} (hD : 0 ≤ D) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (μ err : ℕ → ℝ) (initial : |start-D| ≤ A)
    (centered : |(start-finish) - ∑ j ∈ Finset.range u, μ j| ≤ z)
    (drift : ∀ j < u, |μ j - k*predicted N k D j/((N:ℝ)-j)| ≤ C/N*(err j+c)) :
    |finish - predicted N k D u| ≤
      A+z+C*c+(k:ℝ)^2*D/N + C/N*∑ j ∈ Finset.range u, err j := by
  have hNr : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have pred₀ : predicted N k D 0 = D := by simp [predicted,hNr.ne']
  let dec (j : ℕ) := predicted N k D j - predicted N k D (j+1)
  have telesc : ∑ j ∈ Finset.range u, dec j = D - predicted N k D u := by
    simpa [dec,pred₀] using Finset.sum_range_sub' (predicted N k D) u
  have diff (j : ℕ) (hj : j ∈ Finset.range u) : |dec j - μ j| ≤
      (k:ℝ)^2*D/(N:ℝ)^2 + C/N*(err j+c) := by
    have hju := Finset.mem_range.mp hj
    let g := k*predicted N k D j/((N:ℝ)-j)
    have h₁ := predicted_step (hju.trans_le hu) k hD
    have h₂ := drift j hju
    calc
      _ ≤ |dec j-g| + |μ j-g| := abs_sub_le _ _ _ |>.trans_eq (by rw [abs_sub_comm g])
      _ ≤ _ := add_le_add h₁ h₂
  have absSum := Finset.abs_sum_le_sum_abs (fun j => dec j - μ j) (Finset.range u)
  have sumBound := absSum.trans (Finset.sum_le_sum diff)
  simp only [Finset.sum_sub_distrib,telesc,Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul] at sumBound
  have hr : (u:ℝ) ≤ N := Nat.cast_le.mpr hu
  have b₁ := mul_le_mul_of_nonneg_right hr (show 0 ≤ (k:ℝ)^2*D/(N:ℝ)^2 by positivity)
  have b₂ := mul_le_mul_of_nonneg_right hr (show 0 ≤ C/N*c by positivity)
  have c₁ : (N:ℝ)*((k:ℝ)^2*D/(N:ℝ)^2) = (k:ℝ)^2*D/N := by field_simp
  have c₂ : (N:ℝ)*(C/N*c) = C*c := by field_simp
  rw [c₁] at b₁
  rw [c₂] at b₂
  obtain ⟨il,iu⟩ := abs_le.mp initial
  obtain ⟨cl,cu⟩ := abs_le.mp centered
  obtain ⟨sl,su⟩ := abs_le.mp sumBound
  apply abs_le.mpr
  constructor <;> linarith only [il,iu,cl,cu,sl,su,b₁,b₂]

end DesignThresholds.Shared.Greedy
