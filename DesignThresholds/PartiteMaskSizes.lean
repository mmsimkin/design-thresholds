module

public import DesignThresholds.PartiteClassDensity
public import DesignThresholds.MaskSizes

@[expose] public section

/-! Categorical class sizes and ridge bounds at the scale of a single part. -/
noncomputable section
namespace DesignThresholds.Mask.Partite
open Finset Bulk.Partite Bulk.Product Filter
open scoped Classical
variable {q r n : ℕ}

def wrongClass (σ : ℝ) (full : Finset (Finset (Vertex q n))) (x : Finset (Vertex q n)→Outcome (Palette q r)) :=
  ∃ c, ((slots full x c).card:ℝ)<σ*(n:ℝ)^r ∨ n^r<(slots full x c).card

theorem classes (hr : 0<r) (rq : r≤q) {μ : ℝ} (hm : 0<μ) (smallμ : μ<1) :
    ∃ σ > (0:ℝ),∃ ζ₀ > (0:ℝ),∀ η > (0:ℝ),∀ᶠ n : ℕ in atTop,
    ∀ (ρ ζ : ℝ) (hp : 0≤ρ) (room : μ+ρ≤1) (lam : ℕ) (O : Set (Finset (Vertex q n)))
      (m : Finset (Vertex q n)→ℕ) (Z : Finset (Finset (Vertex q n))),0≤ζ → ζ≤ζ₀ →
      Robust.Instance (partite q n) (Robust.partClasses q n) q r lam n ζ O m Z →
      prob (law (Finset (Vertex q n)) (Palette q r) μ ρ hm.le hp room
        (by simpa only [Palette,Fintype.card_coe,card_ordinary] using Nat.choose_pos rq))
        (wrongClass (r:=r) σ (Bulk.Partite.full r O m lam))≤η := by
  let d := Fintype.card (Palette q r)
  have dp : 0<d := by simpa only [d,Palette,Fintype.card_coe,card_ordinary] using Nat.choose_pos rq
  let π : ℝ := μ/d
  let k : ℝ := (1/2)^r
  let σ := π*k/2
  have pp : 0<π := div_pos hm (Nat.cast_pos.mpr dp)
  have kp : 0<k := by dsimp [k];positivity
  have sp : 0<σ := by dsimp only [σ];positivity
  let τ := min σ ((1-μ)/d)
  have tp : 0<τ := lt_min sp (div_pos (sub_pos.mpr smallμ) (Nat.cast_pos.mpr dp))
  have tm : τ≤σ := min_le_left ..
  have rateCap : d*(π+τ)≤1 := by
    have u : τ*d≤1-μ := (le_div_iff₀ (Nat.cast_pos.mpr dp)).mp (min_le_right ..)
    have eq : (d:ℝ)*π=μ := by dsimp [π]; field_simp
    linarith only [u,eq]
  let K := (2:ℝ)^r*(q+1)
  have kpos : 0<K := by dsimp [K];positivity
  obtain ⟨c,cp,rate⟩ := subset_rate tp
  refine ⟨σ,sp,1/(4*K),by positivity,?_⟩
  intro η ep
  filter_upwards [eventually_ge_atTop (4*r),eventually_ge_atTop 1,
    (Pattern.polynomial_root_tail 0 (2*(d:ℝ)^2) cp).eventually_lt_const ep] with n large hn tiny
  intro ρ ζ hp room lam O m Z zp small data
  let Q := Bulk.Partite.full r O m lam
  let L := law (Finset (Vertex q n)) (Palette q r) μ ρ hm.le hp room dp
  let slice (T c : Palette q r) (x : Finset (Vertex q n)→Outcome (Palette q r)) :=
    marked (typePool Q T) {some (some c)} x
  let bad (ix : Palette q r × Palette q r) (x : Finset (Vertex q n)→Outcome (Palette q r)) :=
    τ*(n:ℝ)^r ≤ |((slice ix.1 ix.2 x).card:ℝ)-(typePool Q ix.1).card*π|
  have each (ix : Palette q r × Palette q r) : prob L (bad ix)≤2*Real.exp (-c*n) := by
    simpa only [bad,slice,L,labelMass,sum_singleton,weight,π,d] using
      rate μ ρ hm.le hp room dp (typePool Q ix.1) {some (some ix.2)} n r hn hr (type_card Q ix.1 (filter_subset ..))
  have step : (n:ℝ)/2≤n-r-(2:ℝ)^r*((q+1)*(ζ*n)) := by
    have cost := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity : 0<4*K)).mp small) (Nat.cast_nonneg n (α:=ℝ))
    have sz : 4*(r:ℝ)≤n := by exact_mod_cast large
    dsimp only [K] at cost
    nlinarith only [cost,sz]
  have incl (x) (failure : wrongClass (r:=r) σ Q x) : ∃ ix∈univ,bad ix x := by
    by_contra avoid
    have gap (T c : Palette q r) : |((slice T c x).card:ℝ)-(typePool Q T).card*π|<τ*(n:ℝ)^r :=
      lt_of_not_ge (fun hit=>avoid ⟨(T,c),mem_univ _,hit⟩)
    obtain ⟨c,lo|hi⟩ := failure
    · have inc : slice c c x⊆slots Q x c := by
        intro f hf
        obtain ⟨part,paint⟩ := mem_filter.mp hf
        exact mem_inter.mpr ⟨(mem_filter.mp part).1,mem_filter.mpr ⟨mem_univ _,mem_singleton.mp paint⟩⟩
      have cap := (Nat.cast_le (α:=ℝ).mpr (card_le_card inc)).trans_lt lo
      have dense := mul_le_mul_of_nonneg_right (many_full data c hr zp step) pp.le
      have almost := (abs_lt.mp (gap c c)).1
      have use := mul_le_mul_of_nonneg_right tm (pow_nonneg (Nat.cast_nonneg n (α:=ℝ)) r)
      dsimp only [σ,k] at cap use
      linarith only [cap,dense,almost,use]
    · have inc : slots Q x c⊆univ.biUnion (fun T=>slice T c x) := by
        intro f hf
        obtain ⟨fq,fc⟩ := mem_inter.mp hf
        have leg := (mem_filter.mp fq).1
        let T : Palette q r := ⟨f.image Prod.fst,mem_ordinary.mpr (mem_partite.mp leg).2⟩
        exact mem_biUnion.mpr ⟨T,mem_univ _,mem_filter.mpr ⟨mem_filter.mpr ⟨fq,rfl⟩,
          mem_singleton.mpr (mem_filter.mp fc).2⟩⟩
      have cap : ((slots Q x c).card:ℝ)≤∑ T : Palette q r,((slice T c x).card:ℝ) := by
        exact_mod_cast (card_le_card inc).trans card_biUnion_le
      have eachUpper (T : Palette q r) : ((slice T c x).card:ℝ)≤(π+τ)*(n:ℝ)^r := by
        have raw : ((typePool Q T).card:ℝ)≤(n:ℝ)^r := by exact_mod_cast type_card Q T (filter_subset ..)
        linarith only [(abs_lt.mp (gap T c)).2,mul_le_mul_of_nonneg_right raw pp.le]
      have sum := cap.trans (sum_le_sum (fun T _=>eachUpper T))
      rw [sum_const,card_univ,nsmul_eq_mul,←mul_assoc] at sum
      have result := sum.trans (mul_le_mul_of_nonneg_right rateCap (pow_nonneg (Nat.cast_nonneg n (α:=ℝ)) r))
      rw [one_mul] at result
      exact (not_lt_of_ge (show n^r≥(slots Q x c).card by exact_mod_cast result)) hi
  have tail := (prob_cover L univ _ bad incl).trans (sum_le_sum (fun ix _=>each ix))
  apply tail.trans (le_trans _ tiny.le)
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_prod,Nat.cast_mul,pow_zero,mul_one]
  dsimp only [d]; ring_nf;exact le_rfl

end DesignThresholds.Mask.Partite
