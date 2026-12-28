module

public import DesignThresholds.Shared.RestrictionProcess
public import DesignThresholds.Shared.GreedyDrift
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

/-! Choosing the restriction parameters from the physical sampling rate in §5. -/
namespace DesignThresholds.Shared.Restriction.Input

/-- At a fixed vertex, the other d−1 vertices distinguish every incident edge
of a simple uniform host. The count also holds for isolated vertices. -/
theorem simple_degree_le {E V : Type*} [DecidableEq V] (bd : E → Finset V)
    {host : Finset E} {vertices : Finset V} {d : ℕ}
    (simple : Set.InjOn bd (host : Set E)) (inside : ∀ e ∈ host, bd e ⊆ vertices)
    (uniform : ∀ e ∈ host, (bd e).card = d) (v : V) :
    (Greedy.through bd host v).card ≤ (vertices.erase v).card.choose (d-1) := by
  rw [← Finset.card_powersetCard]
  apply Finset.card_le_card_of_injOn (fun e => (bd e).erase v)
  · intro e he
    obtain ⟨he,hv⟩ := Finset.mem_filter.mp he
    exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase v (inside e he),
      by rw [Finset.card_erase_of_mem hv, uniform e he]⟩
  · intro e he f hf h
    obtain ⟨he,hev⟩ := Finset.mem_filter.mp he
    obtain ⟨hf,hfv⟩ := Finset.mem_filter.mp hf
    apply simple he hf
    have eq := congrArg (insert v) h
    simpa only [Finset.insert_erase hev, Finset.insert_erase hfv] using eq

/-- A single vertex of degree at least D/2 bounds the scale polynomially in N. -/
theorem degree_scale_le {E V : Type*} [DecidableEq V] (bd : E → Finset V)
    {host : Finset E} {vertices : Finset V} {d N : ℕ} {D : ℝ}
    (simple : Set.InjOn bd (host : Set E)) (inside : ∀ e ∈ host, bd e ⊆ vertices)
    (uniform : ∀ e ∈ host, (bd e).card = d) (size : vertices.card ≤ d*N)
    {v : V} (witness : D/2 ≤ (Greedy.through bd host v).card) :
    D ≤ 2*((d:ℝ)*N)^(d-1) := by
  have cap := (simple_degree_le bd simple inside uniform v).trans (Nat.choose_le_pow _ _)
  have h := cap.trans (Nat.pow_le_pow_left (Finset.card_erase_le.trans size) _)
  have hc : ((Greedy.through bd host v).card:ℝ) ≤ ((d:ℝ)*N)^(d-1) := by exact_mod_cast h
  linarith

/-- For any desired lower bound on h, the explicit threshold max(2,h₀)^16
on pD supplies all the algebraic conditions of the restriction process. -/
theorem rates_of_product {p D h₀ : ℝ} (hD : 0 < D) (hp' : p ≤ 1)
    (large : (max 2 h₀)^16 ≤ p*D) :
    ∃ b : Rates, b.p = p ∧ b.degree = D ∧ b.h = (p*D)^(1/16:ℝ) ∧
      b.Λ = b.h^8/p ∧ b.degree = b.Λ*b.h^8 ∧ h₀ ≤ b.h := by
  let h := (p*D)^(1/16:ℝ)
  have hmax : 0 < max (2:ℝ) h₀ := lt_of_lt_of_le (by norm_num) (le_max_left 2 h₀)
  have pp : 0 < p*D := (pow_pos hmax 16).trans_le large
  have hp : 0 < p := pos_of_mul_pos_left pp hD.le
  have hhpos := Real.rpow_pos_of_pos pp (1/16:ℝ)
  have hhmax : max 2 h₀ ≤ h := by
    have cmp := Real.rpow_le_rpow (pow_nonneg hmax.le 16) large (by norm_num : (0:ℝ) ≤ 1/16)
    have eq : ((max 2 h₀)^16)^(1/16:ℝ) = max 2 h₀ := by
      simpa [one_div] using Real.pow_rpow_inv_natCast hmax.le (by decide : (16:ℕ) ≠ 0)
    rwa [eq] at cmp
  have poweq : h^16 = p*D := by
    simpa [h,one_div] using Real.rpow_inv_natCast_pow pp.le (by decide : (16:ℕ) ≠ 0)
  let b : Rates := ⟨p,h,h^8/p,D,hp,hp',(le_max_left 2 h₀).trans hhmax,
    div_pos (pow_pos hhpos _) hp, by field_simp, hD⟩
  refine ⟨b,rfl,rfl,rfl,rfl,?_,(le_max_right 2 h₀).trans hhmax⟩
  change D = (h^8/p)*h^8
  field_simp
  nlinarith only [poweq]

/-- For N at least d and 2 the logarithmic growth constant depends only on d. -/
theorem log_restriction_h_le {p D : ℝ} {d N : ℕ} (hD : 0 < D) (hp : 0 < p) (hp' : p ≤ 1)
    (hN : 2 ≤ N) (hdN : d ≤ N) (bound : D ≤ 2*((d:ℝ)*N)^(d-1)) :
    Real.log ((p*D)^(1/16:ℝ)) ≤ (2*((d-1:ℕ):ℝ)+1)*Real.log N := by
  have N2 : (2:ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have N0 : (0:ℝ) < N := by linarith
  have hpN : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have dn : (d:ℝ) ≤ N := Nat.cast_le.mpr hdN
  have poly := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ d*N)
    (mul_le_mul_of_nonneg_right dn N0.le) (d-1)
  have cap : p*D ≤ (N:ℝ)*((N:ℝ)*N)^(d-1) :=
    (mul_le_of_le_one_left hD.le hp').trans (bound.trans (mul_le_mul N2 poly (by positivity) N0.le))
  have hlog := Real.log_le_log (mul_pos hp hD) cap
  rw [Real.log_mul N0.ne' (pow_pos (mul_pos N0 N0) _).ne', Real.log_pow,
    Real.log_mul N0.ne' N0.ne'] at hlog
  rw [Real.log_rpow (mul_pos hp hD)]
  nlinarith only [hlog, mul_nonneg (Nat.cast_nonneg (α := ℝ) (d-1)) hpN, hpN]

/-- Restriction parameters for a simple uniform host. The rate p is the given
sampling rate, and h₀ may be chosen before N, D, p and the host. -/
theorem rates_of_simple_host {E V : Type*} [DecidableEq V] (bd : E → Finset V)
    {host : Finset E} {vertices : Finset V} {d N : ℕ} {p D h₀ : ℝ}
    (simple : Set.InjOn bd (host : Set E)) (inside : ∀ e ∈ host, bd e ⊆ vertices)
    (uniform : ∀ e ∈ host, (bd e).card = d) (size : vertices.card ≤ d*N)
    {v : V} (witness : D/2 ≤ (Greedy.through bd host v).card)
    (hN : 2 ≤ N) (hdN : d ≤ N) (hD : 0 < D) (hp' : p ≤ 1)
    (large : (max 2 h₀)^16 ≤ p*D) :
    ∃ b : Rates, b.p = p ∧ b.degree = D ∧ b.h = (p*D)^(1/16:ℝ) ∧
      b.Λ = b.h^8/p ∧ b.degree = b.Λ*b.h^8 ∧ h₀ ≤ b.h ∧
      Real.log b.h ≤ (2*((d-1:ℕ):ℝ)+1)*Real.log N := by
  obtain ⟨b,hp,hdeg,hh,hΛ,hscale,hlarge⟩ := rates_of_product hD hp' large
  refine ⟨b,hp,hdeg,hh,hΛ,hscale,hlarge,?_⟩
  rw [hh]
  exact log_restriction_h_le hD (hp ▸ b.hp) hp' hN hdN
    (degree_scale_le bd simple inside uniform size witness)

end DesignThresholds.Shared.Restriction.Input
