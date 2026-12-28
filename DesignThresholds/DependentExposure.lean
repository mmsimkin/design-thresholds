module

public import DesignThresholds.Bernoulli
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! Conditional upper inclusion moments for a possibly dependent physical
sample. Finite masses keep conditioning meaningful even on a zero-mass fibre. -/
noncomputable section
namespace DesignThresholds.Dependent
open Finset
open scoped Classical
variable {Ω E : Type*} [DecidableEq E]

def mass (w : Ω→ℝ) (U : Finset Ω) := ∑x∈U,w x

def fiber (U : Finset Ω) (P : Ω→Finset E) (R value : Finset E) := U.filter fun x=>P x∩R=value

def Upper (w : Ω→ℝ) (U : Finset Ω) (P : Ω→Finset E) (D : Finset E) (p : ℝ) : Prop :=
  ∀ W⊆D,mass w (U.filter (fun x=>W⊆P x))≤mass w U*p^W.card

def Admissible (stars : Finset (Finset E)) (budget : ℝ) (R : Finset E) : Prop :=
  ∀ S∈stars,S⊆R ∨ ((S∩R).card:ℝ)≤budget

/-- The exposure and moment conditions of Appendix B on the physical block universe. -/
def Exposure (w : Ω→ℝ) (U : Finset Ω) (P : Ω→Finset E) (D : Finset E)
    (stars : Finset (Finset E)) (budget p : ℝ) : Prop :=
  ∀ R⊆D,Admissible stars budget R → ∀ value⊆R,
    Upper w (fiber U P R value) P (D\R) p

theorem mass_nonneg {w : Ω→ℝ} {U : Finset Ω} (nn : ∀x∈U,0≤w x) : 0≤mass w U := sum_nonneg nn

theorem positive_conditioning {w : Ω→ℝ} {U : Finset Ω} (nn : ∀x∈U,0≤w x)
    (P : Ω→Finset E) (D : Finset E) (p : ℝ) :
    Upper w U P D p ↔ (0<mass w U → ∀W⊆D,mass w (U.filter (fun x=>W⊆P x))/mass w U≤p^W.card) := by
  constructor
  · intro upper pos W sub
    exact (div_le_iff₀ pos).mpr ((upper W sub).trans_eq (mul_comm ..))
  · intro positive W sub
    by_cases pos : 0<mass w U
    · exact ((div_le_iff₀ pos).mp (positive pos W sub)).trans_eq (mul_comm ..)
    · have zero := le_antisymm (le_of_not_gt pos) (mass_nonneg nn)
      rw [zero,zero_mul,←zero]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun x hx _=>nn x hx)

omit [DecidableEq E] in
private theorem powersum (S : Finset E) (t : ℝ) :
    (∑W∈S.powerset,t^W.card)=(1+t)^S.card := by
  simpa only [one_pow,mul_one,add_comm t 1] using (sum_pow_mul_eq_add_pow t (1:ℝ) S)

theorem moment_bound {w : Ω→ℝ} {U : Finset Ω} {P : Ω→Finset E} {D L : Finset E} {p : ℝ}
    (upper : Upper w U P D p) (inc : L⊆D) {t : ℝ} (tn : 0≤t) :
    (∑x∈U,w x*(1+t)^(P x∩L).card)≤mass w U*(1+t*p)^L.card := by
  have point (x : Ω) : w x*(1+t)^(P x∩L).card=
      ∑W∈L.powerset,if W⊆P x then w x*t^W.card else 0 := by
    have eq : (P x∩L).powerset=L.powerset.filter (fun W=>W⊆P x) := by
      ext W;simp only [mem_powerset,mem_filter,subset_inter_iff];tauto
    rw [←powersum,mul_sum,eq,sum_filter]
  rw [sum_congr rfl (fun x _=>point x),sum_comm,←powersum,mul_sum]
  apply sum_le_sum
  intro W hw
  have term (x : Ω) : (if W⊆P x then w x*t^W.card else 0)=
      (if W⊆P x then w x else 0)*t^W.card := by split <;> simp
  rw [sum_congr rfl (fun x _=>term x),←sum_mul,←sum_filter]
  have bound := mul_le_mul_of_nonneg_right (upper W ((mem_powerset.mp hw).trans inc)) (pow_nonneg tn W.card)
  convert bound using 1
  · rfl
  rw [mul_pow];ring

/-- Exponential upper tail from the one-sided joint moments, with no
assumptions on negative correlation or independence. -/
theorem list_tail {w : Ω→ℝ} {U : Finset Ω} {P : Ω→Finset E} {D L : Finset E} {p : ℝ}
    (nn : ∀x∈U,0≤w x) (upper : Upper w U P D p) (pn : 0≤p) (inc : L⊆D) {s u : ℝ} (sp : 0≤s) :
    mass w (U.filter (fun x=>u≤((P x∩L).card:ℝ)))≤mass w U*Real.exp ((Real.exp s-1)*p*L.card-s*u) := by
  let t := Real.exp s-1
  have tn : 0≤t := sub_nonneg.mpr (Real.one_le_exp sp)
  have base : 1+t=Real.exp s := by dsimp [t];ring
  have bound := moment_bound upper inc tn
  have eq (x : Ω) : (1+t)^(P x∩L).card=Real.exp (s*(P x∩L).card) := by
    rw [base,mul_comm,Real.exp_natCast_mul]
  have markov : mass w (U.filter (fun x=>u≤((P x∩L).card:ℝ)))*Real.exp (s*u)≤∑x∈U,w x*(1+t)^(P x∩L).card := by
    rw [mass,sum_mul,sum_filter]
    apply sum_le_sum
    intro x hx
    rw [eq]
    split
    · next yes=>exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left yes sp)) (nn x hx)
    · exact mul_nonneg (nn x hx) (Real.exp_pos _).le
  have expBound : (1+t*p)^L.card≤Real.exp (t*p*L.card) := by
    rw [mul_comm _ (L.card:ℝ),Real.exp_natCast_mul]
    apply pow_le_pow_left₀ (by positivity)
    linarith only [Real.add_one_le_exp (t*p)]
  have h := (markov.trans bound).trans (mul_le_mul_of_nonneg_left expBound (mass_nonneg nn))
  rw [Real.exp_sub,←mul_div_assoc,le_div_iff₀ (Real.exp_pos _)]
  exact h

def lossListCutoff (b a K : ℝ) := ((Real.exp ((a+1)/b)-1)*K)⁻¹

theorem cutoff_pos {b a K : ℝ} (bp : 0<b) (ap : 0≤a) (kp : 0<K) : 0<lossListCutoff b a K :=
  inv_pos.mpr (mul_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos (by linarith) bp))) kp)

theorem lose_list {w : Ω→ℝ} {U : Finset Ω} {P : Ω→Finset E} {D L : Finset E} {b a K : ℝ}
    {n s : ℕ} (bp : 0<b) (ap : 0≤a) (kp : 0<K) (np : 1≤n)
    (nn : ∀x∈U,0≤w x) (upper : Upper w U P D (K*Real.log n/(n:ℝ)^s)) (inc : L⊆D)
    (small : (L.card:ℝ)≤lossListCutoff b a K*(n:ℝ)^s) :
    mass w (U.filter (fun x=>b*Real.log n≤((P x∩L).card:ℝ)))≤mass w U*(n:ℝ)^(-a) := by
  let t := (a+1)/b
  have tp : 0<t := div_pos (by linarith) bp
  have n1 : 1≤(n:ℝ) := by exact_mod_cast np
  have lp := Real.log_nonneg n1
  have dp : 0<(n:ℝ)^s := pow_pos (zero_lt_one.trans_le n1) _
  let c := Real.exp t-1
  have cp : 0<c := sub_pos.mpr (Real.one_lt_exp_iff.mpr tp)
  have bound := list_tail nn upper (div_nonneg (mul_nonneg kp.le lp) dp.le) inc tp.le (u:=b*Real.log n)
  have price : c*(K*Real.log n/(n:ℝ)^s)*L.card≤Real.log n := calc
    _ ≤ c*(K*Real.log n/(n:ℝ)^s)*(lossListCutoff b a K*(n:ℝ)^s) := mul_le_mul_of_nonneg_left small (by positivity)
    _ = Real.log n := by change c*_*((c*K)⁻¹*(n:ℝ)^s)=_;field_simp
  apply bound.trans (mul_le_mul_of_nonneg_left _ (mass_nonneg nn))
  rw [Real.rpow_def_of_pos (zero_lt_one.trans_le n1)]
  apply Real.exp_le_exp.mpr
  change c*_*L.card-t*(b*Real.log n)≤_
  rw [←mul_assoc,show t*b=a+1 from div_mul_cancel₀ _ bp.ne']
  linarith only [price]

/-- The list-density cutoff is independent of the order, ambient sample,
revealed value and list chosen on that fibre. -/
theorem sparse_list {u a K : ℝ} (up : 0<u) (ap : 0<a) (kp : 0<K) :
    ∃ δ > (0:ℝ),∀ (n s : ℕ),1≤n → ∀ (w : Ω→ℝ) (U : Finset Ω) (P : Ω→Finset E) (D L : Finset E),
      (∀x∈U,0≤w x) → Upper w U P D (K*Real.log n/(n:ℝ)^s) → L⊆D →
      (L.card:ℝ)≤δ*(n:ℝ)^s →
      mass w (U.filter (fun x=>u*Real.log n≤((P x∩L).card:ℝ)))≤mass w U*(n:ℝ)^(-a) := by
  refine ⟨lossListCutoff u a K,cutoff_pos up ap.le kp,?_⟩
  intro n s np w U P D L nn upper inc small
  exact lose_list up ap.le kp np nn upper inc small

end DesignThresholds.Dependent
