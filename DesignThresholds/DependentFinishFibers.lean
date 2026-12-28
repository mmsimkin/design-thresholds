module

public import DesignThresholds.DependentTrial
public import DesignThresholds.FreshBulk

@[expose] public section

/-! Sum the last physical completion estimate on each complete precover
history, using the original subprobability weights even on empty fibres. -/
noncomputable section
namespace DesignThresholds.Dependent
open Finset Bernoulli
open scoped Classical
variable {X E : Type*} [DecidableEq E]

theorem finish_fibers (w : X → ℝ) (U : Finset X) (P : X → Finset E) (R : Finset E)
    (p δ : ℝ) (good : Finset E → Finset E → Prop) (after : X → Finset E → ℝ)
    [DecidableRel good] (nn : ∀x∈U,0≤w x) (hp : 0≤p) (hp' : p≤1) (hδ : 0≤δ)
    (hone : ∀x∈U,∀H⊆R,after x H≤1)
    (bound : ∀v⊆R,∀H⊆R,good v H →
      (∑x∈fiber U P R v,w x*after x H)≤ mass w (fiber U P R v)*δ) :
    mixed w U R p after ≤ mixed w U R p (fun x H=>if good (P x∩R) H then 0 else 1) + mass w U*δ := by
  rw [mixed_past w U P,mixed_past w U P,←mass_parts w U P R,Finset.sum_mul,←sum_add_distrib]
  apply sum_le_sum
  intro v hv
  let T := fiber U P R v
  have pos : ∀x∈T,0≤w x := fun x hx=>nn x (mem_filter.mp hx).1
  rw [←Bernoulli.expect_const R p (mass w T*δ),←Bernoulli.expect_add]
  apply expect_mono _ hp hp'
  intro H hh
  change (∑x∈T,w x*after x H) ≤ (∑x∈T,w x*(if good (P x∩R) H then 0 else 1))+mass w T*δ
  have eq := sum_congr (s₁:=T) rfl (fun x hx=>congrArg (fun A=>w x*(if good A H then (0:ℝ) else 1)) (mem_filter.mp hx).2)
  rw [eq]
  by_cases yes : good v H
  · simpa [yes] using bound v (mem_powerset.mp hv) H hh yes
  · simp only [yes,if_false,mul_one]
    exact (sum_le_sum (fun x hx=>(mul_le_mul_of_nonneg_left (hone x (mem_filter.mp hx).1 H hh) (pos x hx)).trans_eq (mul_one _))).trans
      (le_add_of_nonneg_right (mul_nonneg (mass_nonneg pos) hδ))

/-- Auxiliary coordinates outside the exposed stars can only improve a monotone
completion event. -/
theorem mixed_restrict {Q R : Finset E} (inc : R⊆Q) (w : X→ℝ) (U : Finset X)
    {p : ℝ} (pn : 0≤p) (p1 : p≤1) (nn : ∀x∈U,0≤w x) (g : X→Finset E→ℝ)
    (down : ∀x∈U,∀H⊆Q,g x H≤g x (H∩R)) : mixed w U Q p g≤ mixed w U R p g := by
  apply (mixed_mono nn Q pn p1 down).trans_eq
  unfold mixed
  apply sum_congr rfl
  intro x _
  rw [Bernoulli.expect_inter Q R inc p (g x)]

theorem degree_remaining {V : Type*} [DecidableEq V] {P Q R v : Finset (Finset V)} (e : Finset V)
    (legal : P⊆Q) (value : P∩R=v) :
    (degree (P∩(Q\R)) e:ℝ)+degree v e=degree P e := by
  have fresh : star (P∩(Q\R)) e=star P e\R := by
    ext t;simp only [star,mem_inter,mem_filter,mem_sdiff];have h := @legal t;tauto
  have old : star v e=star P e∩R := by rw [←value];ext t;simp only [star,mem_filter,mem_inter];tauto
  norm_cast
  change (star _ e).card+(star _ e).card=(star _ e).card
  rw [fresh,old,card_sdiff_add_card_inter]

end DesignThresholds.Dependent
