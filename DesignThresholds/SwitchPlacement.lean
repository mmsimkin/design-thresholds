module

public import DesignThresholds.SwitchGround
public import DesignThresholds.SwitchPositions
public import DesignThresholds.BulkGadgets
public import DesignThresholds.Overload

@[expose] public section

/-! The uncoloured §6 placement supply on each ordered ordinary root. -/
noncomputable section
namespace DesignThresholds.Switch
open Finset
open scoped Classical
variable {q r n : ℕ} {A V : Type*} [DecidableEq A] [Zero A] [Fintype A]
variable [DecidableEq V] [Fintype V]

/-- One assignment places the entire physical switch, including both states.
The tested faces are precisely W. -/
def uncoloured (sw : Pattern q r A) (g : Fin q ↪ V) (good Z : Finset (Finset V)) :=
  (univ : Finset (Fresh q A→V)).filter fun f =>
    Function.Injective (place g f) ∧
    (∀ e∈freshFaces q r A,e.image (place g f)∈good) ∧
    ∀ B∈sw.inactive∪sw.active,B.image (place g f)∉Z

@[simp] theorem mem_uncoloured (sw : Pattern q r A) (g : Fin q ↪ V) (good Z : Finset (Finset V))
    (f : Fresh q A→V) : f ∈ uncoloured sw g good Z ↔
    Function.Injective (place g f) ∧
    (∀ e∈freshFaces q r A,e.image (place g f)∈good) ∧
    ∀ B∈sw.inactive∪sw.active,B.image (place g f)∉Z := by simp [uncoloured]

/-- After exposing an injective assignment to a whole surviving ground,
each tested face survives on its physical image. -/
private theorem allowed (g : Fin q ↪ Fin n) (sw : Pattern q r A) {lam : ℕ} {ζ : ℝ}
    {O : Set (Finset (Fin n))} {m : Finset (Fin n)→ℕ} {Z : Finset (Finset (Fin n))}
    (data : Robust.Instance (ordinary n) {univ} q r lam n ζ O m Z) :
    let pool := Bulk.Extension.ordered (Fresh q A) (records r O m lam) (univ.map g)
    pool \ Overload.losses pool (sw.inactive∪sw.active) (fixed g) slots (fun _ => Z)
      ⊆ uncoloured sw g (plus r O m lam) Z := by
  intro pool f hf
  obtain ⟨hp,safe⟩ := mem_sdiff.mp hf
  obtain ⟨_,inj,off,live⟩ := mem_filter.mp hp
  have injective := (place_injective_iff g f).mpr ⟨inj,off⟩
  refine (mem_uncoloured ..).mpr ⟨injective,?_,?_⟩
  · intro e he
    have sub : e.image (place g f) ⊆ univ.map g ∪ univ.image f := by
      rw [place_image]
      exact union_subset_union (map_subset_map.mpr (subset_univ _)) (image_subset_image (subset_univ _))
    exact plus_of_survives data live sub ((card_image_of_injective _ injective).trans (mem_freshFaces.mp he).1.1)
  · intro B hB bad
    exact safe (Overload.mem_losses.mpr ⟨hp,B,hB,by rwa [←place_image]⟩)

/-- Uniform in the host, the full ordered root and the forbidden family.
Both constants are chosen after fixing only the pattern and its ranks. -/
theorem uniform_uncoloured (sw : Pattern q r A) (hr : 0<r) (rq : r≤q) :
    ∃ c : ℝ, 0<c ∧ ∃ ζ₀ : ℝ, 0<ζ₀ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ ζ : ℝ, 0≤ζ → ζ≤ζ₀ →
    ∀ (lam : ℕ) (O : Set (Finset (Fin n))) (m : Finset (Fin n)→ℕ) (Z : Finset (Finset (Fin n))),
    Robust.Instance (ordinary n) {univ} q r lam n ζ O m Z →
    ∀ g : Fin q ↪ Fin n, (univ.map g).powersetCard r ⊆ plus r O m lam →
      c*(n:ℝ)^(Fintype.card (Fresh q A)) ≤ (uncoloured sw g (plus r O m lam) Z).card := by
  let v := Fintype.card (Fresh q A)
  let c₀ := (1/2:ℝ)^v
  let roles := sw.inactive∪sw.active
  let L : ℝ := ∑ B∈roles, ((q^(slots B).card:ℕ):ℝ)
  have Lpos : 0≤L := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have cpos : 0<c₀ := by dsimp [c₀]; positivity
  let ζ₀ := min (1/(8*(2:ℝ)^(q+v))) (c₀/(2*(L+1)))
  have den : 0<2*(L+1) := mul_pos (by norm_num) (by linarith only [Lpos])
  have ζpos : 0<ζ₀ := lt_min (by positivity) (div_pos cpos den)
  refine ⟨c₀/2,by positivity,ζ₀,ζpos,4*(q+v),?_⟩
  intro n hn ζ hζ tol lam O m Z data g root
  let Q := univ.map g
  have sz : Q.card=q := by simp [Q]
  have baseLive := survives_of_plus (Q:=Q) (sz ▸ rq) root
  let pool := Bulk.Extension.ordered (Fresh q A) (records r O m lam) Q
  have smallζ : ζ*(8*(2:ℝ)^(q+v))≤1 :=
    (le_div_iff₀ (by positivity)).mp (tol.trans (min_le_left ..))
  have large : 4*((q+v:ℕ):ℝ)≤n := by exact_mod_cast hn
  have step : (1/2:ℝ)*n ≤ n-(q+v:ℕ)-(2:ℝ)^(q+v)*(2*(ζ*n)) := by
    nlinarith only [large,mul_le_mul_of_nonneg_right smallζ (Nat.cast_nonneg n (α:=ℝ))]
  have raw := Bulk.Extension.ordered_bound (P:=Fresh q A) _ Q baseLive
    (by positivity : 0≤2*(ζ*n)) (by positivity : 0≤(1/2:ℝ)*n) (records_load data hζ)
    (by simpa only [sz,Fintype.card_fin] using step)
  have base : c₀*(n:ℝ)^v≤pool.card := by simpa only [mul_pow] using raw
  have smallTol : ζ≤c₀/(2*(L+1)) := tol.trans (min_le_right (1/(8*(2:ℝ)^(q+v))) (c₀/(2*(L+1))))
  have budget : ζ*(2*(L+1))≤c₀ := (le_div_iff₀ den).mp smallTol
  have small : L*ζ ≤ c₀/2 := by nlinarith only [budget,hζ]
  have good := Overload.surviving_placements pool roles (fixed g) slots (fun _ => Z) (fun _ => q)
    (n:=n) (b:=1) hζ (by simp)
    (fun _ _ _ hF => mem_ordinary.mp (data.forbidden hF))
    (fun _ hB => (sw.block_width hr g hB).2)
    (fun B hB => Bulk.Fractional.lower_forbidden_degree rq Z data.forbidden hζ data.forbidden_degree _ (sw.block_width hr g hB).1) base
    (by simpa only [one_pow,mul_one] using small)
  exact good.trans (Nat.cast_le.mpr (card_le_card (allowed g sw data)))

end DesignThresholds.Switch
