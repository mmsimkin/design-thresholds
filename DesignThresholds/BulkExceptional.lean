module

public import DesignThresholds.BulkProduct
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Simultaneous degree deviations at prescribed labelled endpoints of sample
paths, including the cylinder of all prescribed physical block outcomes. -/
noncomputable section
open Classical
namespace DesignThresholds.Bulk.Product
variable {E C : Type*} [Fintype E] [DecidableEq E] [DecidableEq C]
variable {Ω : E → Type*} [∀ i, Fintype (Ω i)] (L : Law Ω)

/-- Contributions of one ordinary (or reserve) categorical edge to a set of
specified distinct labelled endpoints. -/
def load (edge : ∀ i, Ω i → Finset C) (G : Finset C) (i : E) (o : Ω i) : ℝ :=
  ((edge i o ∩ G).card:ℝ)

def degree (edge : ∀ i, Ω i → Finset C) (c : C) (x : ∀ i, Ω i) : ℝ :=
  ∑ i, if c ∈ edge i (x i) then 1 else 0

def degreeMean (edge : ∀ i, Ω i → Finset C) (c : C) : ℝ :=
  ∑ i, mean L (fun j o => if c ∈ edge j o then 1 else 0) i

omit [Fintype E] [DecidableEq E] [∀ i, Fintype (Ω i)] in
private theorem load_eq (edge : ∀ i, Ω i → Finset C) (G : Finset C) (i) (o) :
    load edge G i o = ∑ c ∈ G, if c ∈ edge i o then 1 else 0 := by
  simp [load,Finset.inter_comm]

omit [DecidableEq E] [∀ i, Fintype (Ω i)] in
theorem sum_degrees (edge : ∀ i, Ω i → Finset C) (G : Finset C) (x : ∀ i, Ω i) :
    (∑ c ∈ G, degree edge c x) = ∑ i, load edge G i (x i) := by
  simp only [degree,load_eq]
  rw [Finset.sum_comm]

omit [DecidableEq E] in
theorem sum_degreeMean (edge : ∀ i, Ω i → Finset C) (G : Finset C) :
    (∑ c ∈ G, degreeMean L edge c) = ∑ i, mean L (load edge G) i := by
  simp only [degreeMean,mean,load_eq,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

omit [Fintype E] [DecidableEq E] in
private theorem mean_bounds (X : ∀ i, Ω i → ℝ) (i : E) {d : ℝ} (range : ∀ o, 0 ≤ X i o ∧ X i o ≤ d) :
    0 ≤ mean L X i ∧ mean L X i ≤ d := by
  constructor
  · exact Finset.sum_nonneg fun o _ => mul_nonneg (L.nonneg i o) (range o).1
  · apply (Finset.sum_le_sum (s := Finset.univ) (fun o _ => mul_le_mul_of_nonneg_left (range o).2 (L.nonneg i o))).trans_eq
    simp [← Finset.sum_mul,L.total]

/-- For an endpoint set G all deviating in the same direction, the cost of
revealing J is at most d|J| in the aggregate degree, irrespective of |G|.
The cylinder may specify different allowed outcomes at different blocks. -/
theorem exceptional_cylinder (J : Finset E) (allowed : ∀ i, Finset (Ω i))
    (edge : ∀ i, Ω i → Finset C) (G : Finset C) {d : ℕ} (width : ∀ i o, (edge i o).card ≤ d)
    {sgn t gap μ : ℝ} (sign : sgn = 1 ∨ sgn = -1) (ht : 0 ≤ t) (small : t*d ≤ 1)
    (budget : ∑ c ∈ G, degreeMean L edge c ≤ μ) :
    prob L (fun x => cylinder J allowed x ∧
      ∀ c ∈ G, gap ≤ sgn*(degree edge c x-degreeMean L edge c)) ≤
      cylinderMass L J allowed * Real.exp (t^2*d*μ-t*(G.card*gap-J.card*d)) := by
  classical
  let X := load edge G
  have pos (i) (o : Ω i) : 0 ≤ X i o := Nat.cast_nonneg _
  have cap (i) (o : Ω i) : X i o ≤ d := Nat.cast_le.mpr ((Finset.card_le_card Finset.inter_subset_left).trans (width i o))
  have av (i) := mean_bounds L X i (fun o => ⟨pos i o,cap i o⟩)
  have rem : ∑ i ∈ Finset.univ \ J, mean L X i ≤ μ := by
    apply le_trans _ ((sum_degreeMean L edge G).symm.le.trans budget)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => (av _).1)
  have dev (x : ∀ i, Ω i) (_ : cylinder J allowed x)
      (bad : ∀ c ∈ G, gap ≤ sgn*(degree edge c x-degreeMean L edge c)) :
      t*(G.card*gap-J.card*d) ≤ (sgn*t)*(∑ i ∈ Finset.univ \ J, (X i (x i)-mean L X i)) := by
    have full := Finset.sum_le_sum bad
    simp only [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum,Finset.sum_sub_distrib,
      sum_degrees,sum_degreeMean] at full
    change (G.card:ℝ)*gap ≤ sgn*((∑ i, X i (x i)) - ∑ i, mean L X i) at full
    rw [← Finset.sum_sub_distrib,← Finset.sum_sdiff (Finset.subset_univ J),mul_add] at full
    have cost : sgn*∑ i ∈ J, (X i (x i)-mean L X i) ≤ (J.card:ℝ)*d := by
      rw [Finset.mul_sum,← nsmul_eq_mul]
      apply Finset.sum_le_card_nsmul
      intro i _
      rcases sign with rfl | rfl <;> linarith only [pos i (x i),cap i (x i),(av i).1,(av i).2]
    have hh := mul_le_mul_of_nonneg_left (show (G.card:ℝ)*gap-(J.card:ℝ)*d ≤
      sgn*(∑ i ∈ Finset.univ \ J, (X i (x i)-mean L X i)) by linarith only [full,cost]) ht
    linarith only [hh]
  have tail := cylinder_tail L J allowed X (t := sgn*t) (d := d) (fun i _ o => ⟨pos i o,cap i o⟩)
    (by rcases sign with rfl | rfl <;> simpa [abs_of_nonneg ht] using small) _ dev
  apply tail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (Finset.prod_nonneg
    fun i _ => Finset.sum_nonneg fun o _ => L.nonneg i o))
  apply sub_le_sub_right
  have h := mul_le_mul_of_nonneg_left rem (show 0 ≤ t^2*(d:ℝ) by positivity)
  rcases sign with rfl | rfl <;> simpa only [one_mul,neg_one_mul,neg_sq] using h

/-- With u=D^(1/4), a k/3-sized homogeneous group of failing endpoints,
each deviating by at least u³/8, costs exp(-k u²/(65536d)) after prescribing
at most 2k blocks. The numerical constants are independent of the paths. -/
theorem exceptional_rate (J : Finset E) (allowed : ∀ i, Finset (Ω i))
    (edge : ∀ i, Ω i → Finset C) (G : Finset C) {d k : ℕ} (hd : 0 < d)
    (width : ∀ i o, (edge i o).card ≤ d) (many : k ≤ 3*G.card) (few : J.card ≤ 2*k)
    {sgn u : ℝ} (sign : sgn = 1 ∨ sgn = -1) (hu : 1 ≤ u) (big : 96*d ≤ u^3)
    (budget : ∑ c ∈ G, degreeMean L edge c ≤ 2*k*u^4) :
    prob L (fun x => cylinder J allowed x ∧
      ∀ c ∈ G, u^3/8 ≤ sgn*(degree edge c x-degreeMean L edge c)) ≤
      cylinderMass L J allowed * Real.exp (-(k:ℝ)*u^2/(65536*d)) := by
  let t := 1/(192*d*u)
  have dp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have up : 0 < u := zero_lt_one.trans_le hu
  have ht : 0 < t := by dsimp [t]; positivity
  have ts : t*d ≤ 1 := by
    dsimp [t]
    rw [div_mul_eq_mul_div,div_le_one (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hu dp.le,dp]
  have haveTail := exceptional_cylinder L J allowed edge G width sign ht.le ts budget (gap := u^3/8)
  apply haveTail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _)
    (Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun o _ => L.nonneg i o))
  have m : (k:ℝ) ≤ 3*G.card := by exact_mod_cast many
  have f : (J.card:ℝ) ≤ 2*k := by exact_mod_cast few
  have loss : (k:ℝ)*u^3/48 ≤ (G.card:ℝ)*(u^3/8)-J.card*d := by
    linarith only [mul_le_mul_of_nonneg_right m (pow_nonneg up.le 3),
      mul_le_mul_of_nonneg_right f dp.le,mul_le_mul_of_nonneg_left big (Nat.cast_nonneg k)]
  have enough := mul_le_mul_of_nonneg_left loss ht.le
  apply le_trans (sub_le_sub_left enough _)
  dsimp [t]
  field_simp
  nlinarith only [mul_nonneg (Nat.cast_nonneg k) (mul_nonneg (pow_nonneg up.le 4) (sq_nonneg (d:ℝ)))]

end DesignThresholds.Bulk.Product
