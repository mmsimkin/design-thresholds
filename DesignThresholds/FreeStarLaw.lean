module

public import DesignThresholds.PivotSample
public import DesignThresholds.Isolation

@[expose] public section

/-! A uniform one-half success bound for a minimum-degree test in the
unconditioned product of the free coordinates. -/
noncomputable section
namespace DesignThresholds.Process.Arrival
open Finset Bernoulli
open scoped Classical
variable {E : Type} [DecidableEq E]

private theorem card_moments (Q : Finset E) (p : ℝ) :
    Bernoulli.expect Q p (fun H=>(H.card:ℝ))=p*Q.card ∧
    Bernoulli.expect Q p (fun H=>(H.card:ℝ)^2)=(p*Q.card)^2+p*Q.card*(1-p) := by
  induction Q using Finset.induction_on with
  | empty => simp [Bernoulli.expect,weight]
  | @insert x Q hx ih =>
    have c (H : Finset E) (hH : H⊆Q) : ((insert x H).card:ℝ)=(H.card:ℝ)+1 := by
      rw [card_insert_of_notMem (fun h=>hx (hH h)),Nat.cast_add_one]
    have one := Bernoulli.expect_congr (Q:=Q) p c
    have two := Bernoulli.expect_congr (Q:=Q) p (X:=fun H=>((insert x H).card:ℝ)^2)
      (Y:=fun H=>((H.card:ℝ)^2+2*H.card)+1) (fun H hH=>by rw [c H hH];ring)
    rw [expect_add,Bernoulli.expect_const,ih.1] at one
    rw [expect_add,expect_add,Bernoulli.expect_const,expect_const_mul,ih.1,ih.2] at two
    constructor <;> rw [expect_insert hx,card_insert_of_notMem hx,Nat.cast_add_one]
    · rw [ih.1,one];ring
    · rw [ih.2,two];ring

theorem free_star_half (Q S : Finset E) {p : ℝ} (hp : 0≤p) (pu : p≤1) (k : ℕ)
    (large : 32≤p*(S∩Q).card) (small : (k:ℝ)≤3*(p*(S∩Q).card)/4) :
    1/2≤prob Q p (fun H=>k≤(S∩H).card) := by
  let J := S∩Q
  let μ := p*J.card
  have nn : 0≤μ := mul_nonneg hp (Nat.cast_nonneg _)
  have eq : prob Q p (fun H=>k≤(S∩H).card)=prob J p (fun H=>k≤H.card) := by
    rw [←prob_inter Q J inter_subset_right p]
    apply prob_congr p
    intro H hH
    have same : H∩J=S∩H := by dsimp [J];rw [inter_left_comm,inter_eq_left.mpr hH]
    rw [same]
  rw [eq]
  obtain ⟨first,second⟩ := card_moments J p
  have variance : Bernoulli.expect J p (fun H=>((H.card:ℝ)-μ)^2)=μ*(1-p) := by
    calc _ = Bernoulli.expect J p (fun H=>((H.card:ℝ)^2-(2*μ)*H.card)+μ^2) :=
             Bernoulli.expect_congr p (fun _ _=>by ring)
         _ = _ := by rw [expect_add,expect_sub,expect_const_mul,Bernoulli.expect_const,first,second];dsimp only [μ];ring
  let fail (H : Finset E) := ¬k≤H.card
  have fee := event_bound J hp pu fail (fun H=>((H.card:ℝ)-μ)^2) ((μ/4)^2)
    (fun _ _=>sq_nonneg _) (fun H _ missed=>by
      have few : (H.card:ℝ)≤k := Nat.cast_le.mpr (Nat.le_of_lt (Nat.lt_of_not_ge missed))
      have lost : μ/4≤μ-H.card := by linarith only [few,small]
      nlinarith only [sq_nonneg (μ-H.card-μ/4),mul_nonneg (show 0≤μ-H.card-μ/4 by linarith only [lost]) nn])
  rw [variance,show prob J p fail=1-prob J p (fun H=>k≤H.card) from prob_not ..] at fee
  have lp : 32≤μ := large
  have strong : 2*μ≤(μ/4)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr lp) nn]
  by_contra! bad
  have high := mul_lt_mul_of_pos_left (by linarith only [bad] : 1/2<1-prob J p (fun H=>k≤H.card)) (show 0<(μ/4)^2 by positivity)
  nlinarith only [high,fee,strong,mul_nonneg nn hp]

end DesignThresholds.Process.Arrival
