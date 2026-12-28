module

public import DesignThresholds.MaskHost
public import DesignThresholds.MaskSwitch
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

/-! Simultaneous near-regularity on all physical vertices of the common mask. -/
noncomputable section
namespace DesignThresholds.Mask
open Finset Bulk.Product Filter
open scoped Classical

def degreeConstant (q r : ℕ) (μ : ℝ) : ℝ :=
  ((q.choose r-1).factorial*(μ/q.choose r)^(q.choose r-1))/(q-r).factorial

theorem degreeConstant_pos {q r : ℕ} (rq : r≤q) {μ : ℝ} (hp : 0<μ) : 0<degreeConstant q r μ := by
  have h : 0<(q.choose r:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos rq)
  unfold degreeConstant
  positivity

def irregular {n : ℕ} (q r : ℕ) (μ θ : ℝ) (full Z : Finset (Finset (Fin n)))
    (x : Finset (Fin n)→Outcome (Palette q r)) :=
  ∃ e∈vertices full x, let H := ordinaryHost q r full Z x
    let k := degreeConstant q r μ*(n:ℝ)^(q-r)
    let size : ℝ := (Shared.Greedy.through (powersetCard r) H e).card
    size<(1-2*θ)*k ∨ (1+θ)*k<size

/-- For every prescribed tolerance one small input defect density works before
the instance is known. All vertex degrees of the realised physical host lie
in the same deterministic relative interval, except with probability at most η. -/
theorem ordinary_near_regular {q r : ℕ} (rq:r<q) {μ θ : ℝ} (hm : 0<μ) (ht : 0<θ) :
    ∃ δ₀ > (0:ℝ), ∀ η > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ (ρ ζ : ℝ) (hp : 0≤ρ) (room : μ+ρ≤1) (lam : ℕ) (O : Set (Finset (Fin n)))
        (m : Finset (Fin n)→ℕ) (Z : Finset (Finset (Fin n))), 0≤ζ → ζ≤δ₀ →
        Robust.Instance (ordinary n) {univ} q r lam n ζ O m Z →
        prob (law (Finset (Fin n)) (Palette q r) μ ρ hm.le hp room
          (by simpa only [Palette,Fintype.card_coe,card_ordinary] using Nat.choose_pos rq.le))
          (irregular q r μ θ (Switch.plus r O m lam) Z) ≤ η := by
  let π : ℝ := (q.choose r-1).factorial*(μ/q.choose r)^(q.choose r-1)
  let K := degreeConstant q r μ
  have kp : 0<K := degreeConstant_pos rq.le hm
  have piPos : 0<π := by
    have hc : 0<(q.choose r:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos rq.le)
    dsimp [π]; positivity
  have colors : Fintype.card (Palette q r)=q.choose r := by simp [Palette]
  have inh : 0<Fintype.card (Palette q r) := colors ▸ Nat.choose_pos rq.le
  obtain ⟨c,hc,rate⟩ := ordinary_rainbow_degrees rq (mul_pos ht kp)
  obtain ⟨δ₀,dp,N,strong⟩ := Bulk.Extension.uniform_strong_blocks rq.le ht
  refine ⟨δ₀,dp,?_⟩
  intro η ηp
  have tail := Pattern.polynomial_root_tail r (2*(q.choose r:ℝ)) hc
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1,tail.eventually_lt_const ηp] with n hn hn1 tiny
  intro ρ ζ hp room lam O m Z non small data
  let full := Switch.plus r O m lam
  let L := law (Finset (Fin n)) (Palette q r) μ ρ hm.le hp room inh
  let objs (e) := Bulk.Extension.strongBlocks q r e O m lam ∅ Z
  let choices := (ordinary n r) ×ˢ (univ : Finset (Palette q r))
  let bad (i : Finset (Fin n) × Palette q r) (x : Finset (Fin n)→Outcome (Palette q r)) :=
    θ*K*(n:ℝ)^(q-r) ≤ |((tested (objs i.1) (fun B => rainbow (otherFaces r i.1 B) (univ.erase i.2)) x).card:ℝ)
      -(objs i.1).card*π|
  have pool (e) : objs e⊆star (ordinary n q) e := fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
  have each (i) (hi:i∈choices) : prob L (bad i)≤2*Real.exp (-c*n) := by
    simpa only [bad,colors,π,K] using (rate n (Palette q r) i.1 i.2 (objs i.1) μ ρ hm.le hp room inh hn1
      (mem_product.mp hi).1 (pool _) colors)
  have incl (x) (fail : irregular q r μ θ full Z x) : ∃ i∈choices,bad i x := by
    obtain ⟨e,ev,fail⟩ := fail
    obtain ⟨ef,col,ec⟩ := mem_filter.mp ev
    have er := (mem_filter.mp ef).1
    have same := rooted_host O m Z x ef ec colors.symm
    have lo := strong n hn ζ non small lam O m ∅ Z data (empty_subset _) (fun I _ => by simp [degree]; positivity)
      e er (mem_filter.mp ef).2.1
    have up := Nat.cast_le (α:=ℝ).mpr (card_le_card (pool e))
    rw [card_ordinary_star e ((mem_ordinary.mp er).trans_le rq.le),mem_ordinary.mp er] at up
    have uu : ((objs e).card:ℝ)≤(n:ℝ)^(q-r)/(q-r).factorial := calc
      _ ≤ _ := up.trans (Nat.choose_le_pow_div ..)
      _ ≤ _ := by gcongr; exact_mod_cast Nat.sub_le n r
    change (1-θ)*(n:ℝ)^(q-r)/(q-r).factorial ≤ ((objs e).card:ℝ) at lo
    let v : ℝ := (n:ℝ)^(q-r)
    have piK : π=(q-r).factorial*K := by dsimp [π,K,degreeConstant]; field_simp
    have lower : (1-θ)*(K*v)≤(objs e).card*π := by
      apply le_trans _ (mul_le_mul_of_nonneg_right lo piPos.le)
      rw [piK]; dsimp only [v]; field_simp; rfl
    have upper : ((objs e).card:ℝ)*π≤K*v := by
      apply (mul_le_mul_of_nonneg_right uu piPos.le).trans
      rw [piK]; dsimp only [v]; field_simp; rfl
    refine ⟨(e,col),mem_product.mpr ⟨er,mem_univ _⟩,?_⟩
    change θ*K*v ≤ |(_ : ℝ)-_| 
    change (_:ℝ)<(1-2*θ)*(K*v) ∨ (1+θ)*(K*v)<_ at fail
    rw [same] at fail
    rcases fail with low|high
    · apply le_trans _ (neg_le_abs _)
      linarith only [low,lower]
    · apply le_trans _ (le_abs_self _)
      linarith only [high,upper]
  have summed := (prob_cover L choices _ bad incl).trans (sum_le_sum each)
  apply summed.trans (le_trans _ tiny.le)
  rw [sum_const,nsmul_eq_mul,show choices.card=(n.choose r)*(q.choose r) by
    dsimp only [choices]; rw [card_product,card_ordinary,card_univ,colors],Nat.cast_mul]
  have ub : (n.choose r:ℝ)≤(n:ℝ)^r := by exact_mod_cast Nat.choose_le_pow n r
  calc
    _ ≤ (n:ℝ)^r*(q.choose r:ℝ)*(2*Real.exp (-c*n)) := by gcongr
    _ = _ := by ring

end DesignThresholds.Mask
