module

/-
Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license. See vendor/cslib-frontier/LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner

Modified for Lean 4.37.1 to use the module system and current Mathlib.

Modified for the Lean 4.28 port from cslib-frontier revision
f94cbdcf742ad773666384ac98f30f0ee19763e7. Source: FiniteAbelian.lean, retaining the transform, reindexing and Parseval proofs.
-/

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators ComplexConjugate

namespace Cslib.Fourier

variable {G : Type*} [AddCommGroup G] [Fintype G]

private theorem expect_char_mul_conj (χ₀ χ : AddChar G ℂ) :
    𝔼 x : G, χ₀ x * conj (χ x) = if χ = χ₀ then 1 else 0 := by
  have hprod : (fun x : G => χ₀ x * conj (χ x)) = fun x => (χ₀ - χ) x := by
    funext x
    rw [sub_eq_add_neg, AddChar.add_apply, AddChar.neg_apply, AddChar.map_neg_eq_conj]
  rw [hprod, AddChar.expect_eq_ite]
  simp only [sub_eq_zero, eq_comm]

/-- Normalized complex Fourier transform on a finite abelian group `G`, bundled as a `ℂ`-linear
equivalence `(G → ℂ) ≃ₗ[ℂ] (AddChar G ℂ → ℂ)` sending `f` to `χ ↦ 𝔼 x : G, f x * conj (χ x)`,
with inverse `g ↦ x ↦ ∑ χ : AddChar G ℂ, g χ * χ x`. -/
noncomputable def fourierCoeff : (G → ℂ) ≃ₗ[ℂ] (AddChar G ℂ → ℂ) where
  toFun f χ := 𝔼 x : G, f x * conj (χ x)
  invFun g x := ∑ χ : AddChar G ℂ, g χ * χ x
  map_add' f g := by
    funext χ
    simp only [Pi.add_apply, add_mul, Finset.expect_add_distrib]
  map_smul' c f := by
    funext χ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_expect]
  left_inv f := by
    classical
    funext x
    have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    calc ∑ χ : AddChar G ℂ, (𝔼 y : G, f y * conj (χ y)) * χ x
        = (Fintype.card G : ℂ)⁻¹ *
            ∑ χ : AddChar G ℂ, ∑ y : G, f y * (conj (χ y) * χ x) := by
          simp_rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul, Finset.mul_sum, Finset.sum_mul,
            mul_assoc]
      _ = (Fintype.card G : ℂ)⁻¹ * ∑ y : G, f y * ∑ χ : AddChar G ℂ, χ (x - y) := by
          rw [Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun χ _ => ?_
          rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj, mul_comm (χ x)]
      _ = (Fintype.card G : ℂ)⁻¹ * (f x * (Fintype.card G : ℂ)) := by
          simp_rw [AddChar.sum_apply_eq_ite, sub_eq_zero, mul_ite, mul_zero, Finset.sum_ite_eq,
            Finset.mem_univ, ite_true]
      _ = f x := by
          rw [mul_comm (f x), inv_mul_cancel_left₀ hcard]
  right_inv g := by
    funext χ
    calc 𝔼 x : G, (∑ ψ : AddChar G ℂ, g ψ * ψ x) * conj (χ x)
        = ∑ ψ : AddChar G ℂ, g ψ * 𝔼 x : G, ψ x * conj (χ x) := by
          simp_rw [Finset.sum_mul, mul_assoc, Finset.expect_sum_comm, Finset.mul_expect]
      _ = g χ := by
          simp_rw [expect_char_mul_conj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
            Finset.mem_univ, ite_true]

theorem fourierCoeff_apply (f : G → ℂ) (χ : AddChar G ℂ) :
    fourierCoeff f χ = 𝔼 x : G, f x * conj (χ x) := by
  rfl

theorem fourierCoeff_symm_apply (g : AddChar G ℂ → ℂ) (x : G) :
    fourierCoeff.symm g x = ∑ χ : AddChar G ℂ, g χ * χ x := by
  rfl

theorem fourierCoeff_eq_inv_mul_sum (f : G → ℂ) (χ : AddChar G ℂ) :
    fourierCoeff f χ = (Fintype.card G : ℂ)⁻¹ * ∑ x : G, f x * conj (χ x) := by
  rw [fourierCoeff_apply, Fintype.expect_eq_sum_div_card, div_eq_inv_mul]

/-- Translation rule: shifting the input by `a` multiplies the `χ`-coefficient by `χ a`. -/
theorem fourierCoeff_translate (f : G → ℂ) (a : G) (χ : AddChar G ℂ) :
    fourierCoeff (fun x => f (x + a)) χ = χ a * fourierCoeff f χ := by
  rw [fourierCoeff_apply, fourierCoeff_apply, Finset.mul_expect]
  refine Fintype.expect_equiv (Equiv.addRight a) _ _ fun x => ?_
  have hχ : conj (χ x) = χ a * conj (χ (x + a)) := by
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    congr 1
    abel
  rw [Equiv.coe_addRight, hχ]
  ring

/-- Pullback along an additive group isomorphism `φ : G ≃+ H` acts on characters by
precomposition with `φ.symm`. -/
theorem fourierCoeff_comp_addEquiv {H : Type*} [AddCommGroup H] [Fintype H]
    (φ : G ≃+ H) (f : H → ℂ) (χ : AddChar G ℂ) :
    fourierCoeff (f ∘ φ) χ = fourierCoeff f (χ.compAddMonoidHom φ.symm.toAddMonoidHom) := by
  simp only [fourierCoeff_apply, Function.comp_apply, AddChar.compAddMonoidHom_apply,
    AddEquiv.coe_toAddMonoidHom]
  exact Fintype.expect_equiv φ.toEquiv _ _ fun x => by
    rw [AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe, φ.symm_apply_apply]

/-- **Fourier inversion** over any finite abelian group `G`: `∑ χ, f̂(χ) * χ x = f x`. -/
theorem sum_fourierCoeff_mul_char (f : G → ℂ) (x : G) :
    ∑ χ : AddChar G ℂ, fourierCoeff f χ * χ x = f x :=
  congrFun (fourierCoeff.symm_apply_apply f) x

/-- **Plancherel identity** over any finite abelian group `G`:
`∑ χ, f̂(χ) * conj (ĝ(χ)) = 𝔼 x, f x * conj (g x)`. -/
theorem sum_fourierCoeff_mul_conj (f g : G → ℂ) :
    ∑ χ : AddChar G ℂ, fourierCoeff f χ * conj (fourierCoeff g χ) =
      𝔼 x : G, f x * conj (g x) := by
  have hrew : ∀ x : G, f x * conj (g x) =
      ∑ χ : AddChar G ℂ, fourierCoeff f χ * (χ x * conj (g x)) := fun x => by
    conv_lhs => rw [← sum_fourierCoeff_mul_char f x]
    simp_rw [Finset.sum_mul, mul_assoc]
  simp_rw [hrew, Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [← Finset.mul_expect]
  congr 1
  rw [fourierCoeff_apply, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    map_div₀, map_sum, map_natCast]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by rw [map_mul, Complex.conj_conj, mul_comm]
/-- **Parseval identity** over any finite abelian group `G`:
`∑ χ, ‖f̂(χ)‖² = 𝔼 x, ‖f x‖²`. -/
theorem sum_norm_sq_fourierCoeff (f : G → ℂ) :
    ∑ χ : AddChar G ℂ, ‖fourierCoeff f χ‖ ^ 2 = 𝔼 x : G, ‖f x‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_expect]
  simpa only [Complex.mul_conj, Complex.normSq_eq_norm_sq] using
    sum_fourierCoeff_mul_conj f f


end Cslib.Fourier
