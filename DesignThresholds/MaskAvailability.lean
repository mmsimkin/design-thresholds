module

public import DesignThresholds.MaskSwitch
public import DesignThresholds.SwitchPlacement

@[expose] public section

/-! One positive placement constant for every ordered ordinary root in the
full-demand complex, before any role restriction or installation. -/
noncomputable section
namespace DesignThresholds.Mask
open Finset Bulk.Product Filter
open scoped Classical

variable {q r : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Zero A]

def available {n : ℕ} (sw : Switch.Pattern q r A) (g : Fin q ↪ Fin n) (full Z : Finset (Finset (Fin n)))
    (x : Finset (Fin n)→Outcome (Palette q r)) :=
  tested (Switch.uncoloured sw g full Z) (coloredPlacement g) x

def shortPlacements {n : ℕ} (sw : Switch.Pattern q r A) (α : ℝ) (full Z : Finset (Finset (Fin n)))
    (x : Finset (Fin n)→Outcome (Palette q r)) :=
  ∃ g : Fin q ↪ Fin n, (univ.map g).powersetCard r⊆full ∧
    ((available sw g full Z x).card:ℝ)<α*(n:ℝ)^Fintype.card (Switch.Fresh q A)

/-- The placement count (2) in the common mask. The positive placement
constant precedes the reserve density, the input tolerance, and the error. -/
theorem ordinary_switch_supply (sw : Switch.Pattern q r A) (hr : 0<r) (rq : r≤q)
    (vpos : 0<Fintype.card (Switch.Fresh q A)) {μ : ℝ} (hm : 0<μ) :
    ∃ α > (0:ℝ), ∃ δ₀ > (0:ℝ), ∀ η > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ (ρ ζ : ℝ) (hp : 0≤ρ) (room : μ+ρ≤1) (lam : ℕ) (O : Set (Finset (Fin n)))
        (m : Finset (Fin n)→ℕ) (Z : Finset (Finset (Fin n))), 0≤ζ → ζ≤δ₀ →
        Robust.Instance (ordinary n) {univ} q r lam n ζ O m Z →
        prob (law (Finset (Fin n)) (Palette q r) μ ρ hm.le hp room
          (by simpa only [Palette,Fintype.card_coe,card_ordinary] using Nat.choose_pos rq)) (shortPlacements sw α (Switch.plus r O m lam) Z) ≤ η := by
  let d := Fintype.card (Palette q r)
  have dp : 0<d := by simpa only [d,Palette,Fintype.card_coe,card_ordinary] using Nat.choose_pos rq
  let π := (μ/d)^(Switch.freshFaces q r A).card
  have pp : 0<π := pow_pos (div_pos hm (Nat.cast_pos.mpr dp)) _
  obtain ⟨k,hk,δ,hd,N,ground⟩ := Switch.uniform_uncoloured sw hr rq
  let α := π*k/2
  have ap : 0<α := by dsimp only [α]; positivity
  obtain ⟨c,hc,colors⟩ := switch_colors q r A vpos ap
  refine ⟨α,ap,δ,hd,?_⟩
  intro η ηp
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1,
    (Pattern.polynomial_root_tail q 2 hc).eventually_lt_const ηp] with n hn hn1 tiny
  intro ρ ζ hp room lam O m Z non small data
  let full := Switch.plus r O m lam
  let L := law (Finset (Fin n)) (Palette q r) μ ρ hm.le hp room dp
  let pool (g : Fin q ↪ Fin n) := Switch.uncoloured sw g full Z
  let bad (g : Fin q ↪ Fin n) (x : Finset (Fin n)→Outcome (Palette q r)) :=
    α*(n:ℝ)^Fintype.card (Switch.Fresh q A) ≤ |((available sw g full Z x).card:ℝ)-(pool g).card*π|
  have each (g : Fin q ↪ Fin n) : prob L (bad g)≤2*Real.exp (-c*n) :=
    colors n g (pool g) μ ρ hm.le hp room dp hn1 (fun f h => ((Switch.mem_uncoloured ..).mp h).1)
  have incl (x) (fail : shortPlacements sw α full Z x) : ∃ g∈univ,bad g x := by
    obtain ⟨g,good,smallCount⟩ := fail
    have supply := ground n hn ζ non small lam O m Z data g good
    refine ⟨g,mem_univ _,?_⟩
    apply le_trans _ (neg_le_abs _)
    have many := mul_le_mul_of_nonneg_right supply pp.le
    dsimp only [α,full,pool] at smallCount ⊢
    linarith only [many,smallCount]
  have bound := (prob_cover L univ _ bad incl).trans (sum_le_sum (fun g _ => each g))
  apply bound.trans (le_trans _ tiny.le)
  rw [sum_const,card_univ,nsmul_eq_mul]
  have card : Fintype.card (Fin q ↪ Fin n)≤n^q := by
    simpa only [Fintype.card_fun,Fintype.card_fin] using
      Fintype.card_le_of_injective (fun g : Fin q ↪ Fin n => g.toFun) (fun _ _ eq => DFunLike.coe_injective eq)
  calc
    _ ≤ (n:ℝ)^q*(2*Real.exp (-c*n)) := mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity)
    _ = _ := by ring

end DesignThresholds.Mask
