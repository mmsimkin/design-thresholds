module

public import DesignThresholds.MaskSizes
public import DesignThresholds.MaskSwitch

@[expose] public section

/-! Positive density of each slot class on the physical host. -/
noncomputable section
namespace DesignThresholds.Mask
open Finset Bulk.Product Filter
open scoped Classical

def smallClass {q r n : ℕ} (α : ℝ) (full : Finset (Finset (Fin n))) (x : Finset (Fin n)→Outcome (Palette q r)) :=
  ∃ c : Palette q r, ((slots full x c).card:ℝ)<α*(n:ℝ)^r

theorem ordinary_classes {q r : ℕ} (hr:0<r) (rq:r≤q) {μ : ℝ} (hm:0<μ) :
    ∃ α > (0:ℝ), ∃ δ₀ > (0:ℝ), ∀ η > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ (ρ ζ : ℝ) (hp : 0≤ρ) (room : μ+ρ≤1) (lam : ℕ) (O : Set (Finset (Fin n)))
        (m : Finset (Fin n)→ℕ) (Z : Finset (Finset (Fin n))), 0≤ζ → ζ≤δ₀ →
        Robust.Instance (ordinary n) {univ} q r lam n ζ O m Z →
        prob (law (Finset (Fin n)) (Palette q r) μ ρ hm.le hp room
          (by simpa only [Palette,Fintype.card_coe,card_ordinary] using Nat.choose_pos rq))
          (smallClass (r:=r) α (Switch.plus r O m lam)) ≤ η := by
  let d := Fintype.card (Palette q r)
  have dp : 0<d := by simpa only [d,Palette,Fintype.card_coe,card_ordinary] using Nat.choose_pos rq
  let π : ℝ := μ/d
  let k : ℝ := (1/2)^r/r.factorial
  let α := π*k/2
  have pp : 0<π := div_pos hm (Nat.cast_pos.mpr dp)
  have kp : 0<k := by dsimp [k]; positivity
  have ap : 0<α := by dsimp only [α];positivity
  let δ₀ := 1/(8*(2:ℝ)^r)
  have dpos : 0<δ₀ := by dsimp [δ₀];positivity
  obtain ⟨c,hc,rate⟩ := subset_rate ap
  refine ⟨α,ap,δ₀,dpos,?_⟩
  intro η ηp
  filter_upwards [eventually_ge_atTop (4*r),eventually_ge_atTop 1,
    (Pattern.polynomial_root_tail 0 (2*(d:ℝ)) hc).eventually_lt_const ηp] with n large hn tiny
  intro ρ ζ hp room lam O m Z nn small data
  let full := Switch.plus r O m lam
  let L := law (Finset (Fin n)) (Palette q r) μ ρ hm.le hp room dp
  let bad (i : Palette q r) (x : Finset (Fin n)→Outcome (Palette q r)) :=
    α*(n:ℝ)^r≤|((slots full x i).card:ℝ)-full.card*π|
  have cap : full.card≤n^r := (card_le_card (filter_subset ..)).trans ((card_ordinary n r).trans_le (Nat.choose_le_pow n r))
  have each (i : Palette q r) : prob L (bad i)≤2*Real.exp (-c*n) := by
    have eq (x : Finset (Fin n)→Outcome (Palette q r)) : marked full {some (some i)} x=slots full x i := by
      ext f; simp [marked,slots,colorClass]
    simpa only [eq,labelMass,sum_singleton,weight,π,d,bad,L] using rate μ ρ hm.le hp room dp full {some (some i)} n r hn hr cap
  have bb : ζ*(8*(2:ℝ)^r)≤1 := (le_div_iff₀ (by positivity)).mp small
  have rl : 4*(r:ℝ)≤n := by exact_mod_cast large
  have many := many_full hr nn data (by
    nlinarith only [rl,mul_le_mul_of_nonneg_right bb (Nat.cast_nonneg n (α:=ℝ))])
  have incl (x) (fail : smallClass (r:=r) α full x) : ∃ i∈univ,bad i x := by
    obtain ⟨i,low⟩ := fail
    refine ⟨i,mem_univ _,?_⟩
    apply le_trans _ (neg_le_abs _)
    change k*(n:ℝ)^r≤full.card at many
    have paid := mul_le_mul_of_nonneg_right many pp.le
    dsimp only [α] at low ⊢
    linarith only [paid,low]
  have b := (prob_cover L univ _ bad incl).trans (sum_le_sum (fun i _ => each i))
  apply b.trans (le_trans _ tiny.le)
  rw [sum_const,nsmul_eq_mul,card_univ,pow_zero,mul_one]
  dsimp only [d]
  linarith only [le_refl ((Fintype.card (Palette q r):ℝ)*Real.exp (-c*n))]

end DesignThresholds.Mask
