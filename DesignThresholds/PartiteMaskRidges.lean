module

public import DesignThresholds.MaskSizes
public import DesignThresholds.PartiteGround

@[expose] public section

/-! Per-ridge physical degree of the common mask or its disjoint reserve. -/
noncomputable section
namespace DesignThresholds.Mask.Partite
open Finset Bulk.Product Bulk.Partite Filter
open scoped Classical
variable {q r n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]

def ridgeExcess (r : ℕ) (p : ℝ) (full : Finset (Finset (Vertex q n))) (labels : Finset (Outcome C))
    (x : Finset (Vertex q n)→Outcome C) :=
  ∃I∈partite q n (r-1),2*q*p*n<(degree (marked full labels x) I:ℝ)

theorem ridge_star_le (hr : 0<r) (Q : Finset (Finset (Vertex q n))) (legal : Q⊆partite q n r)
    (I : Finset (Vertex q n)) (sz : I.card=r-1) : (star Q I).card≤q*n := by
  have sub : star Q I⊆(univ : Finset (Vertex q n)).image (fun i=>insert i I) := by
    intro f hf
    obtain ⟨hq,inc⟩ := mem_filter.mp hf
    have rk := (mem_partite.mp (legal hq)).1
    obtain ⟨v,eq⟩ := card_eq_one.mp (show (f\I).card=1 by rw [card_sdiff_of_subset inc];omega)
    refine mem_image.mpr ⟨v,mem_univ _,?_⟩
    simpa [eq,union_comm] using (union_sdiff_of_subset inc)
  exact (card_le_card sub).trans (card_image_le.trans_eq (by simp))

theorem ridges (hr : 0<r) (rq : r≤q) {p η : ℝ} (pp : 0<p) (ep : 0<η) :
    ∀ᶠ n : ℕ in atTop, ∀ (C : Type*) [Fintype C] [DecidableEq C] (μ ρ : ℝ)
      (hm : 0≤μ) (hp : 0≤ρ) (room : μ+ρ≤1) (inh : 0<Fintype.card C)
      (full : Finset (Finset (Vertex q n))) (labels : Finset (Outcome C)),
      full⊆partite q n r → labelMass μ ρ labels=p →
      prob (law (Finset (Vertex q n)) C μ ρ hm hp room inh) (ridgeExcess r p full labels)≤η := by
  obtain ⟨c,hc,b⟩ := subset_rate pp
  filter_upwards [eventually_ge_atTop 1,(Pattern.polynomial_root_tail (r-1) (2*(q.choose (r-1):ℝ)) hc).eventually_lt_const ep]
    with n hn tiny
  intro C _ _ μ ρ hm hp room inh full labels legal mass
  let L := law (Finset (Vertex q n)) C μ ρ hm hp room inh
  let bad (I : Finset (Vertex q n)) (x : Finset (Vertex q n)→Outcome C) := 2*q*p*n<(degree (marked full labels x) I:ℝ)
  have qpos : 0<q := lt_of_lt_of_le hr rq
  have single (I) (hf : I∈partite q n (r-1)) : prob L (bad I)≤2*Real.exp (-c*n) := by
    let Q := star full I
    have cap := ridge_star_le hr full legal I (mem_partite.mp hf).1
    have rate := b μ ρ hm hp room inh Q labels (q*n) 1 (Nat.mul_pos qpos hn) (by decide) (by simpa using cap)
    have step (x) : degree (marked full labels x) I=(marked Q labels x).card := by
      simp [degree,Q,star,marked,filter_filter,and_comm]
    have tail : 2*Real.exp (-c*(q*n:ℕ))≤2*Real.exp (-c*n) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      rw [Nat.cast_mul]
      have le : (n:ℝ)≤q*n := by exact_mod_cast Nat.le_mul_of_pos_left n qpos
      linarith only [mul_le_mul_of_nonneg_left le hc.le]
    apply (prob_le_of_imp L _ _ (fun x h=>?_)).trans (rate.trans tail)
    change 2*q*p*n<(_ : ℝ) at h
    rw [step] at h
    rw [mass,pow_one,Nat.cast_mul]
    apply le_trans _ (le_abs_self _)
    have cnt : (Q.card:ℝ)≤(q:ℝ)*n := by exact_mod_cast cap
    linarith only [h,mul_le_mul_of_nonneg_right cnt pp.le]
  have sum := (prob_cover L (partite q n (r-1)) _ bad (fun x (h:ridgeExcess r p full labels x)=>h)).trans
    (sum_le_sum single)
  apply sum.trans (le_trans _ tiny.le)
  rw [sum_const,nsmul_eq_mul,card_partite,Nat.cast_mul,Nat.cast_pow]
  ring_nf; exact le_rfl

end DesignThresholds.Mask.Partite
