module

/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license. See vendor/cslib-frontier/LICENSE.
Authors: Christian Reitwiessner

Modified for Lean 4.37.1 to use the module system and current Mathlib.

Modified for the Lean 4.28 port from cslib-frontier revision
f94cbdcf742ad773666384ac98f30f0ee19763e7. Source: Shear.lean and ZModProd.lean, retaining the two shears, the two-dimensional
Fourier transform, Parseval, and their transformation rules.
-/

public import DesignThresholds.GabberGalil.Fourier
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

@[expose] public section

namespace Cslib

variable {R : Type*} [CommRing R]

/-- The shear `(x, y) ↦ (x + k * y, y)` of `R × R`, as a permutation. -/
def shearFst (k : R) : Equiv.Perm (R × R) where
  toFun v := (v.1 + k * v.2, v.2)
  invFun v := (v.1 - k * v.2, v.2)
  left_inv _ := Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv _ := Prod.ext (sub_add_cancel _ _) rfl

/-- The shear `(x, y) ↦ (x, y + k * x)` of `R × R`, as a permutation. -/
def shearSnd (k : R) : Equiv.Perm (R × R) where
  toFun v := (v.1, v.2 + k * v.1)
  invFun v := (v.1, v.2 - k * v.1)
  left_inv _ := Prod.ext rfl (add_sub_cancel_right _ _)
  right_inv _ := Prod.ext rfl (sub_add_cancel _ _)

@[simp]
theorem shearFst_apply (k : R) (v : R × R) : shearFst k v = (v.1 + k * v.2, v.2) :=
  rfl

@[simp]
theorem shearSnd_apply (k : R) (v : R × R) : shearSnd k v = (v.1, v.2 + k * v.1) :=
  rfl

/-- The inverse of a shear is the opposite shear. -/
theorem shearFst_symm (k : R) : (shearFst k).symm = shearFst (-k) :=
  Equiv.ext fun v => Prod.ext (show v.1 - k * v.2 = v.1 + -k * v.2 by ring) rfl

/-- The inverse of a shear is the opposite shear. -/
theorem shearSnd_symm (k : R) : (shearSnd k).symm = shearSnd (-k) :=
  Equiv.ext fun v => Prod.ext rfl (show v.2 - k * v.1 = v.2 + -k * v.1 by ring)

end Cslib

namespace ZMod

open Finset ComplexConjugate Cslib.Fourier

variable {N : ℕ} [NeZero N]

private noncomputable def prodChar : (ZMod N × ZMod N) ≃+ AddChar (ZMod N × ZMod N) ℂ :=
  AddEquiv.ofBijective
    ({ toFun ξ :=
         { toFun v := stdAddChar (ξ.1 * v.1 + ξ.2 * v.2)
           map_zero_eq_one' := by simp
           map_add_eq_mul' v w := by
             rw [← AddChar.map_add_eq_mul]
             congr 1
             simp only [Prod.fst_add, Prod.snd_add]
             ring }
       map_zero' := by
         ext v
         simp
       map_add' ξ ζ := by
         ext v
         simp only [AddChar.coe_mk, AddChar.add_apply, ← AddChar.map_add_eq_mul,
           Prod.fst_add, Prod.snd_add]
         congr 1
         ring } : (ZMod N × ZMod N) →+ AddChar (ZMod N × ZMod N) ℂ)
    (by
      rw [Fintype.bijective_iff_injective_and_card, AddChar.card_eq]
      refine ⟨fun ξ ζ h ↦ Prod.ext ?_ ?_, rfl⟩
      · exact injective_stdAddChar (by simpa using DFunLike.congr_fun h (1, 0))
      · exact injective_stdAddChar (by simpa using DFunLike.congr_fun h (0, 1)))

private theorem prodChar_apply (ξ v : ZMod N × ZMod N) :
    prodChar ξ v = stdAddChar (ξ.1 * v.1 + ξ.2 * v.2) :=
  rfl

/-- The discrete Fourier transform of `f : ZMod N × ZMod N → ℂ` at the frequency `ξ`:
`∑ v, e (-(ξ.1 * v.1 + ξ.2 * v.2)) * f v` with `e = ZMod.stdAddChar`. -/
noncomputable def dftProd (f : ZMod N × ZMod N → ℂ) (ξ : ZMod N × ZMod N) : ℂ :=
  ∑ v, stdAddChar (-(ξ.1 * v.1 + ξ.2 * v.2)) * f v

private theorem dftProd_eq_fourierCoeff (f : ZMod N × ZMod N → ℂ) (ξ : ZMod N × ZMod N) :
    dftProd f ξ = (Fintype.card (ZMod N × ZMod N) : ℂ) * fourierCoeff f (prodChar ξ) := by
  rw [fourierCoeff_eq_inv_mul_sum,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), dftProd]
  exact sum_congr rfl fun v _ ↦ by rw [prodChar_apply, ← AddChar.map_neg_eq_conj, mul_comm]

/-- The transform at the zero frequency is the sum of the values. -/
@[simp]
theorem dftProd_zero (f : ZMod N × ZMod N → ℂ) : dftProd f 0 = ∑ v, f v := by
  simp [dftProd]

/-- **Plancherel's identity** on `ZMod N × ZMod N`:
`∑ ξ, conj (dftProd f ξ) * dftProd g ξ = (N : ℂ) ^ 2 * ∑ v, conj (f v) * g v`. -/
theorem sum_conj_mul_dftProd (f g : ZMod N × ZMod N → ℂ) :
    ∑ ξ, conj (dftProd f ξ) * dftProd g ξ = (N : ℂ) ^ 2 * ∑ v, conj (f v) * g v := by
  have hcard : (Fintype.card (ZMod N × ZMod N) : ℂ) = (N : ℂ) ^ 2 := by
    simp [Fintype.card_prod, sq]
  have hne : ((N : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  simp_rw [dftProd_eq_fourierCoeff, map_mul, map_natCast, hcard,
    show ∀ a b : ℂ, (N : ℂ) ^ 2 * a * ((N : ℂ) ^ 2 * b) = ((N : ℂ) ^ 2 * (N : ℂ) ^ 2) * (b * a)
      by intros; ring, ← mul_sum]
  rw [Fintype.sum_equiv prodChar.toEquiv
      (fun ξ ↦ fourierCoeff g (prodChar ξ) * conj (fourierCoeff f (prodChar ξ)))
      (fun χ ↦ fourierCoeff g χ * conj (fourierCoeff f χ)) fun _ ↦ rfl,
    sum_fourierCoeff_mul_conj, Fintype.expect_eq_sum_div_card, hcard, mul_assoc,
    mul_div_cancel₀ _ hne]
  exact congrArg _ (sum_congr rfl fun _ _ ↦ mul_comm _ _)

/-- **Parseval's identity** on `ZMod N × ZMod N`. -/
theorem sum_norm_sq_dftProd (f : ZMod N × ZMod N → ℂ) :
    ∑ ξ, ‖dftProd f ξ‖ ^ 2 = N ^ 2 * ∑ v, ‖f v‖ ^ 2 := by
  have hcard : (Fintype.card (ZMod N × ZMod N) : ℝ) = (N : ℝ) ^ 2 := by
    simp [Fintype.card_prod, sq]
  have hne : ((N : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  simp_rw [dftProd_eq_fourierCoeff, norm_mul, Complex.norm_natCast, mul_pow, ← mul_sum]
  rw [Fintype.sum_equiv prodChar.toEquiv (fun ξ ↦ ‖fourierCoeff f (prodChar ξ)‖ ^ 2)
      (fun χ ↦ ‖fourierCoeff f χ‖ ^ 2) fun _ ↦ rfl,
    sum_norm_sq_fourierCoeff, Fintype.expect_eq_sum_div_card, hcard, sq ((N : ℝ) ^ 2),
    mul_assoc, mul_div_cancel₀ _ hne]

/-- **Translation** multiplies the transform at `ξ` by `e (ξ.1 * t.1 + ξ.2 * t.2)`. -/
theorem dftProd_comp_add (f : ZMod N × ZMod N → ℂ) (t ξ : ZMod N × ZMod N) :
    dftProd (fun v ↦ f (v + t)) ξ = stdAddChar (ξ.1 * t.1 + ξ.2 * t.2) * dftProd f ξ := by
  rw [dftProd_eq_fourierCoeff, dftProd_eq_fourierCoeff, fourierCoeff_translate, prodChar_apply,
    mul_left_comm]

private def shearFstAddEquiv (k : ZMod N) : (ZMod N × ZMod N) ≃+ (ZMod N × ZMod N) where
  __ := Cslib.shearFst k
  map_add' v w := Prod.ext (by simp only [Cslib.shearFst, Prod.fst_add, Prod.snd_add]; ring) rfl

private def shearSndAddEquiv (k : ZMod N) : (ZMod N × ZMod N) ≃+ (ZMod N × ZMod N) where
  __ := Cslib.shearSnd k
  map_add' v w := Prod.ext rfl (by simp only [Cslib.shearSnd, Prod.fst_add, Prod.snd_add]; ring)

/-- **The shear `(x, y) ↦ (x + k * y, y)`** acts on frequencies by `(a, b) ↦ (a, b - k * a)`. -/
theorem dftProd_comp_shearFst (f : ZMod N × ZMod N → ℂ) (k : ZMod N) (ξ : ZMod N × ZMod N) :
    dftProd (fun v ↦ f (v.1 + k * v.2, v.2)) ξ = dftProd f (ξ.1, ξ.2 - k * ξ.1) := by
  simp only [dftProd_eq_fourierCoeff]
  congr 1
  refine (fourierCoeff_comp_addEquiv (shearFstAddEquiv k) f (prodChar ξ)).trans
    (congrArg _ <| DFunLike.ext _ _ fun v ↦ ?_)
  change stdAddChar (ξ.1 * (v.1 - k * v.2) + ξ.2 * v.2) =
    stdAddChar (ξ.1 * v.1 + (ξ.2 - k * ξ.1) * v.2)
  congr 1
  ring

/-- **The shear `(x, y) ↦ (x, y + k * x)`** acts on frequencies by `(a, b) ↦ (a - k * b, b)`. -/
theorem dftProd_comp_shearSnd (f : ZMod N × ZMod N → ℂ) (k : ZMod N) (ξ : ZMod N × ZMod N) :
    dftProd (fun v ↦ f (v.1, v.2 + k * v.1)) ξ = dftProd f (ξ.1 - k * ξ.2, ξ.2) := by
  simp only [dftProd_eq_fourierCoeff]
  congr 1
  refine (fourierCoeff_comp_addEquiv (shearSndAddEquiv k) f (prodChar ξ)).trans
    (congrArg _ <| DFunLike.ext _ _ fun v ↦ ?_)
  change stdAddChar (ξ.1 * v.1 + ξ.2 * (v.2 - k * v.1)) =
    stdAddChar ((ξ.1 - k * ξ.2) * v.1 + ξ.2 * v.2)
  congr 1
  ring

/-- The transform is additive. -/
theorem dftProd_add (f g : ZMod N × ZMod N → ℂ) : dftProd (f + g) = dftProd f + dftProd g := by
  ext ξ
  simp only [dftProd_eq_fourierCoeff, map_add, Pi.add_apply, mul_add]


end ZMod
