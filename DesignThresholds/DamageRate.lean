module

public import DesignThresholds.RootedRate

@[expose] public section

/-! Uniform normalization of the prefix charge in Lemma 10 and selection of root types. -/
noncomputable section
namespace DesignThresholds.Damage
open Filter Topology

/-- A partite ridge may have damaged roots of several types. Each historical time can
choose its own type with this lower bound on the number of distinct physical roots. -/
theorem frequent_root_type {E I : Type*} [DecidableEq I] (roots : Finset E) (types : Finset I)
    (kind : E → I) (valid : ∀ e ∈ roots, kind e ∈ types) (nonempty : types.Nonempty) :
    ∃ i ∈ types, roots.card ≤ types.card * (roots.filter (kind · = i)).card := by
  classical
  obtain ⟨i,hi,hmax⟩ := types.exists_max_image (fun i => (roots.filter (kind · = i)).card) nonempty
  refine ⟨i,hi,?_⟩
  have eq := Finset.sum_card_fiberwise_eq_card_filter roots types kind
  rw [Finset.filter_eq_self.mpr valid] at eq
  calc
    roots.card = ∑ j ∈ types, (roots.filter (kind · = j)).card := eq.symm
    _ ≤ ∑ _j ∈ types, (roots.filter (kind · = i)).card := Finset.sum_le_sum (fun j hj => hmax j hj)
    _ = _ := by simp

/-- Partition the historical ridges by their selected type. A uniform bound for each
type sums over the fixed set of types, even if the selections depend on the sample. -/
theorem sum_ridge_types {V I : Type*} [DecidableEq I] (L : Finset (Finset V)) (types : Finset I)
    (chosen : Finset V → I) (valid : ∀ R ∈ L, chosen R ∈ types) {a : ℝ}
    (bound : ∀ i ∈ types, ((L.filter (chosen · = i)).card:ℝ) ≤ a) :
    (L.card:ℝ) ≤ types.card*a := by
  have split := Finset.sum_card_fiberwise_eq_card_filter L types chosen
  rw [Finset.filter_eq_self.mpr valid] at split
  rw [← split,Nat.cast_sum]
  exact (Finset.sum_le_sum bound).trans_eq (by simp [nsmul_eq_mul])

/-- Once the reserve density is fixed, sufficiently sparse retirements and original
defects cost at most a twelfth of the rooted density in the historical loss count. -/
theorem small_local_losses (l u : ℕ) (hu : 0 < u) {ambient n v p χ ζ : ℝ}
    (hn : 0 ≤ n) (hv : 0 ≤ v) (hχ : 0 ≤ χ+ζ) (hV : v ≤ ambient*n)
    (sparse : l*ambient^(u-1)*(χ+ζ) ≤ p/12) :
    l*v^(u-1)*(χ*n+ζ*n) ≤ p*n^u/12 := by
  rw [← add_mul]
  apply ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hv hV _) (Nat.cast_nonneg l)) (mul_nonneg hχ hn))).trans
  rw [mul_pow]
  have hnU : n^(u-1)*n = n^u := by rw [← pow_succ,Nat.sub_add_cancel hu]
  calc
    _ = (l*ambient^(u-1)*(χ+ζ))*(n^(u-1)*n) := by ring
    _ ≤ _ := by rw [hnU]; linarith only [mul_le_mul_of_nonneg_right sparse (pow_nonneg hn u)]

/-- κ depends on the fixed positional complexity, the ambient vertex factor and η only.
In particular it is chosen before the Bernoulli reserve density. -/
theorem choose_damage_tolerance (k u B : ℕ) {η a : ℝ} (hη : 0 < η) (ha : 0 ≤ a) :
    ∃ κ > (0:ℝ), ∀ b : ℕ, b ≤ B → η/8 ≤ η/4-2*κ*b*(k:ℝ)^k*a^u := by
  let M := (B:ℝ)*(k:ℝ)^k*a^u
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨η/(16*(1+M)), by positivity, ?_⟩
  intro b hB
  have h : (b:ℝ)*(k:ℝ)^k*a^u ≤ M := by dsimp [M]; gcongr
  have hle : (b:ℝ)*(k:ℝ)^k*a^u / (1+M) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have heq : 2*(η/(16*(1+M)))*b*(k:ℝ)^k*a^u = η/8*((b:ℝ)*(k:ℝ)^k*a^u/(1+M)) := by field_simp; ring
  rw [heq]
  linarith only [mul_le_mul_of_nonneg_left hle (show 0 ≤ η/8 by positivity)]

/-- Convert the actual discrepancy (a n)^(k+u+1−1/4) to an arbitrary tolerance
on the number of damaged ridges, uniformly over all finite prefixes. At k=0 this
can force zero deletions. -/
theorem few_damaged_ridges (k u : ℕ) {η D a B ε : ℝ} (hη : 0 < η) (hD : 0 < D)
    (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {count : ℕ} {coeff : ℝ}, η/8 ≤ coeff →
      coeff*D*(n:ℝ)^(u+1)*count ≤ B*(a*n)^(((k+u+1:ℕ):ℝ)-1/4) →
      (count:ℝ) < ε*(n:ℝ)^k := by
  let m : ℝ := ((k+u+1:ℕ):ℝ)-1/4
  let C := B*a^m
  have decay := (tendsto_rpow_neg_atTop (show (0:ℝ)<1/4 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have vanish : Tendsto (fun n : ℕ => C*(n:ℝ)^(-(1/4:ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using decay.const_mul C
  filter_upwards [eventually_gt_atTop 0,vanish.eventually_lt_const (show 0 < η/8*D*ε by positivity)] with n hn help
  intro count coeff hcoeff charge
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have norm : (a*n)^m = a^m*((n:ℝ)^(-(1/4:ℝ))*(n:ℝ)^k*(n:ℝ)^(u+1)) := by
    rw [Real.mul_rpow ha.le hn'.le, ← Real.rpow_natCast, ← Real.rpow_add hn', ← Real.rpow_natCast,
      ← Real.rpow_add hn']
    dsimp [m]
    push_cast
    congr 2; ring
  change _ ≤ B*(a*n)^m at charge
  rw [norm] at charge
  have scale : 0 < (η/8*D)*(n:ℝ)^(u+1) := by positivity
  apply lt_of_mul_lt_mul_left (a := (η/8*D)*(n:ℝ)^(u+1))
  · calc
      _ ≤ coeff*D*(n:ℝ)^(u+1)*count := by gcongr
      _ ≤ _ := charge
      _ = (C*(n:ℝ)^(-(1/4:ℝ)))*((n:ℝ)^k*(n:ℝ)^(u+1)) := by dsimp [C]; ring
      _ < (η/8*D*ε)*((n:ℝ)^k*(n:ℝ)^(u+1)) := mul_lt_mul_of_pos_right help (by positivity)
      _ = _ := by ring
  · exact scale.le

end DesignThresholds.Damage
