module

public import DesignThresholds.MaskHost
public import DesignThresholds.BulkBalls

@[expose] public section

/-! Physical ridge degrees of the mask and reserve, and size of the colour
classes on the good full-demand faces. -/
noncomputable section
namespace DesignThresholds.Mask
open Finset Bulk.Product Filter
open scoped Classical
variable {E C : Type*} [DecidableEq E] [Fintype E] [DecidableEq C] [Fintype C]

def marked (Q : Finset E) (labels : Finset (Outcome C)) (x : E→Outcome C) :=
  Q.filter (fun i => x i∈labels)

def labelMass (μ ρ : ℝ) (labels : Finset (Outcome C)) :=
  ∑ o∈labels,weight μ ρ o

/-- Any fixed subset of the outcomes can be counted on a face pool.
The exponent is uniform in all probabilities and all pools of the stated size. -/
theorem subset_rate {ε : ℝ} (ep : 0<ε) :
    ∃ c > (0:ℝ), ∀ {E C : Type*} [DecidableEq E] [Fintype E] [DecidableEq C] [Fintype C]
      (μ ρ : ℝ) (hm : 0≤μ) (hp : 0≤ρ) (room : μ+ρ≤1) (inh : 0<Fintype.card C)
      (Q : Finset E) (labels : Finset (Outcome C)) (n u : ℕ), 0<n → 0<u → Q.card≤n^u →
      prob (law E C μ ρ hm hp room inh) (fun x => ε*(n:ℝ)^u ≤
        |((marked Q labels x).card:ℝ)-Q.card*labelMass μ ρ labels|)≤2*Real.exp (-c*n) := by
  obtain ⟨c,hc,b⟩ := count_rate 1 1 ep
  refine ⟨c,hc,?_⟩
  intro E C _ _ _ _ μ ρ hm hp room inh Q labels n u hn hu cap
  let L := law E C μ ρ hm hp room inh
  let pass (i : E) (x : E→Outcome C) := x i∈labels
  have mass (i : E) : prob L (pass i)=labelMass μ ρ labels := by
    have eq : pass i=cylinder {i} (fun _ => labels) := by funext x; simp [pass,cylinder]
    rw [eq,prob_cylinder]
    simp [cylinderMass,L,law,labelMass]
  have load (i : E) : (Q.filter (fun a => i∈({a}:Finset E))).card≤1*n^(u-1) := by
    have sub : Q.filter (fun a => i∈({a}:Finset E))⊆{i} := fun _ h => mem_singleton.mpr (mem_singleton.mp (mem_filter.mp h).2).symm
    exact (card_le_card sub).trans ((card_singleton i).trans_le (by simpa using Nat.one_le_pow (u-1) n hn))
  have z := b L Q pass (fun i => {i}) n u hn hu cap (by simp) load
    (fun a _ x y eq => by simp only [pass,eq a (mem_singleton_self a)])
  have eq (x) : tested Q pass x=marked Q labels x := by ext i; simp [tested,marked,pass]
  simpa only [mass,sum_const,nsmul_eq_mul,L,eq] using z

def colourLabels (C : Type*) [Fintype C] [DecidableEq C] : Finset (Outcome C) :=
  univ.image (fun c : C => some (some c))

@[simp] theorem colourLabels_mass (μ ρ : ℝ) (inh : 0<Fintype.card C) :
    labelMass μ ρ (colourLabels C)=μ := by
  unfold labelMass colourLabels
  rw [sum_image (fun _ _ _ _ h => Option.some.inj (Option.some.inj h))]
  simp only [weight,sum_const,card_univ,nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr inh.ne']

/-- Ridge bounds for the actual restricted reserve and mask. The statement
also includes all ridges outside the current good complex. -/
def ridgeExcess {n : ℕ} (r : ℕ) (p : ℝ) (full : Finset (Finset (Fin n))) (labels : Finset (Outcome C))
    (x : Finset (Fin n)→Outcome C) :=
  ∃ I∈ordinary n (r-1), 2*p*n<(degree (marked full labels x) I:ℝ)

theorem uniform_ridges {r : ℕ} (hr:0<r) {p η : ℝ} (pp:0<p) (ep:0<η) :
    ∀ᶠ n : ℕ in atTop, ∀ (C : Type*) [Fintype C] [DecidableEq C] (μ ρ : ℝ)
      (hm : 0≤μ) (hp : 0≤ρ) (room : μ+ρ≤1) (inh : 0<Fintype.card C)
      (full : Finset (Finset (Fin n))) (labels : Finset (Outcome C)),
      full⊆ordinary n r → labelMass μ ρ labels=p →
      prob (law (Finset (Fin n)) C μ ρ hm hp room inh) (ridgeExcess r p full labels)≤η := by
  obtain ⟨c,hc,b⟩ := subset_rate pp
  filter_upwards [eventually_ge_atTop 1,(Pattern.polynomial_root_tail (r-1) 2 hc).eventually_lt_const ep] with n hn tiny
  intro C _ _ μ ρ hm hp room inh full labels uni mass
  let L := law (Finset (Fin n)) C μ ρ hm hp room inh
  let bad (I : Finset (Fin n)) (x : Finset (Fin n)→Outcome C) := 2*p*n<(degree (marked full labels x) I:ℝ)
  have single (I) (hi:I∈ordinary n (r-1)) : prob L (bad I)≤2*Real.exp (-c*n) := by
    let Q := star full I
    have cnt : Q.card ≤ n^1 := calc
      _ ≤ (star (ordinary n r) I).card := card_le_card (filter_subset_filter _ uni)
      _ ≤ _ := by
        rw [card_ordinary_star I ((mem_ordinary.mp hi).trans_le (Nat.sub_le ..)),mem_ordinary.mp hi,
          show r-(r-1)=1 by omega,Nat.choose_one_right,pow_one]
        exact Nat.sub_le .. 
    have eq (x) : degree (marked full labels x) I=(marked Q labels x).card := by
      simp [degree,marked,Q,star,filter_filter,and_comm]
    apply (prob_le_of_imp L _ _ (fun x h => ?_)).trans (b μ ρ hm hp room inh Q labels n 1 hn (by decide) cnt)
    change 2*p*n<(_ : ℝ) at h
    rw [eq] at h
    rw [mass,pow_one]
    apply le_trans _ (le_abs_self _)
    have le : (Q.card:ℝ)≤n := by exact_mod_cast (cnt.trans_eq (pow_one n))
    linarith only [h,mul_le_mul_of_nonneg_right le pp.le]
  have sum := (prob_cover L (ordinary n (r-1)) _ bad (fun x (h:ridgeExcess r p full labels x) => h)).trans
    (sum_le_sum single)
  apply sum.trans (le_trans _ tiny.le)
  rw [sum_const,nsmul_eq_mul,card_ordinary]
  have cnt : (n.choose (r-1):ℝ)≤(n:ℝ)^(r-1) := by exact_mod_cast Nat.choose_le_pow n (r-1)
  calc
    _ ≤ (n:ℝ)^(r-1)*(2*Real.exp (-c*n)) := by gcongr
    _ = _ := by ring

/-- The empty root supplies a positive density of full-demand faces,
including when r=1. -/
theorem many_full {q r lam n : ℕ} (hr:0<r) {ζ : ℝ} (non:0≤ζ)
    {O : Set (Finset (Fin n))} {m : Finset (Fin n)→ℕ} {Z : Finset (Finset (Fin n))}
    (data : Robust.Instance (ordinary n) {univ} q r lam n ζ O m Z)
    (step : (n:ℝ)/2≤n-r-2^r*(2*(ζ*n))) :
    ((1/2:ℝ)^r/(r.factorial))*(n:ℝ)^r≤(Switch.plus r O m lam).card := by
  let records := Switch.records r O m lam
  let live := Switch.empty_survives (m:=m) (lam:=lam) hr data.empty_good
  have b := Bulk.Extension.layer_bound records ∅ r live (show 0≤2*(ζ*n) by positivity)
    (show 0≤(n:ℝ)/2 by positivity) (Switch.records_load data non) (by simpa using step)
  have sub : Bulk.Extension.layer records ∅ r ⊆ Switch.plus r O m lam := by
    intro S hs
    obtain ⟨_,_,sz,ok⟩ := mem_filter.mp hs
    exact Switch.plus_of_survives data ok (Subset.rfl) (by simpa using sz)
  have le := (mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ).mpr (card_le_card sub)) (Nat.cast_nonneg r.factorial)).trans'
    b
  rw [div_mul_eq_mul_div,div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos r))]
  convert le using 1 <;> ring

end DesignThresholds.Mask
