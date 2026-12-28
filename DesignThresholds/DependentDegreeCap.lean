module

public import DesignThresholds.DependentBulkTails
public import DesignThresholds.DependentBulkBalls

@[expose] public section

/-! Main-degree control on the untouched domain, uniformly on exposure fibres.
All subsequent auxiliary outcomes keep their original law. -/
noncomputable section
namespace DesignThresholds.Dependent
open Finset Bulk Bulk.Product
open scoped Classical
variable {X E F : Type*} [Fintype E] [DecidableEq E] [DecidableEq F]
variable {w : X→ℝ} {U : Finset X} {P : X→Finset E} {D : Finset E} {p : ℝ}

def mainCap (A R : ℝ) := (Real.exp 1-1)*A+R

theorem main_cap_nonneg {A R : ℝ} (ap : 0≤A) (rp : 0≤R) : 0≤mainCap A R :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp (by norm_num))) ap) rp

theorem main_degree_cap (nn : ∀x∈U,0≤w x) (upper : Upper w U P D p) (pp : 0≤p)
    (bd : E→Finset F) (roots : Finset F) (inside : ∀i,bd i⊆roots)
    {n : ℕ} (np : 1≤n) {A R : ℝ} (ap : 0≤A) (rp : 0≤R)
    (mean : ∀f∈roots,p*((D∩star bd f).card:ℝ)≤A*Real.log n) :
    mass w (U.filter (fun x=>∃f,mainCap A R*Real.log n<(((P x∩D)∩star bd f).card:ℝ)))≤
      roots.card*(mass w U*(n:ℝ)^(-R)) := by
  let bad (f : F) (x : X) := mainCap A R*Real.log n<(((P x∩D)∩star bd f).card:ℝ)
  have np' : 1≤(n:ℝ) := by exact_mod_cast np
  have lp := Real.log_nonneg np'
  have zp : 0<(n:ℝ) := zero_lt_one.trans_le np'
  apply (mass_cover nn roots _ bad ?_).trans
  · apply (sum_le_sum (g:=fun _=>mass w U*(n:ℝ)^(-R)) ?_).trans_eq (by simp)
    intro f hf
    let S := D∩star bd f
    have tail := list_tail nn upper pp (show S⊆D from inter_subset_left) (s:=1) (u:=mainCap A R*Real.log n) (by norm_num)
    have ex : (Real.exp 1-1)*p*S.card-1*(mainCap A R*Real.log n)≤Real.log n*(-R) := by
      have h := mul_le_mul_of_nonneg_left (mean f hf) (sub_nonneg.mpr (Real.one_le_exp (by norm_num : (0:ℝ)≤1)))
      dsimp only [mainCap,S]
      linarith only [h]
    apply le_trans _ (tail.trans (mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr ex).trans_eq (Real.rpow_def_of_pos zp _).symm) (mass_nonneg nn)))
    apply sum_le_sum_of_subset_of_nonneg _ (fun x hx _=>nn x (mem_filter.mp hx).1)
    intro x hx
    obtain ⟨hx,high⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,by simpa only [bad,S,inter_assoc] using high.le⟩
  · rintro x _ ⟨f,high⟩
    refine ⟨f,?_,high⟩
    by_contra missing
    have none : star bd f=∅ := eq_empty_iff_forall_notMem.mpr (fun i hi=>missing (inside i (mem_filter.mp hi).2))
    rw [none,inter_empty,card_empty,Nat.cast_zero] at high
    exact (mul_nonneg (main_cap_nonneg ap rp) lp).not_gt high

theorem joint_good_bound {Ω : E→Type*} [∀i,Fintype (Ω i)] (L : Law Ω)
    (nn : ∀x∈U,0≤w x) (G : X→Prop) (B : X→(∀i,Ω i)→Prop) {ε : ℝ} (ep : 0≤ε)
    (good : ∀x∈U,G x → prob L (B x)≤ε) :
    jointMass w U L B≤mass w U*ε+mass w (U.filter (fun x=>¬G x)) := by
  simp only [jointMass,mass,sum_filter,sum_mul,←sum_add_distrib]
  apply sum_le_sum
  intro x hx
  by_cases ok : G x
  · simpa only [not_true_eq_false,ok,if_false,add_zero] using mul_le_mul_of_nonneg_left (good x hx ok) (nn x hx)
  · have total : prob L (B x)≤1 := by
      apply (prob_le_of_imp L _ (cylinder ∅ (fun i=>univ)) (by simp [cylinder])).trans
      simp [prob_cylinder,cylinderMass]
    have one := mul_le_mul_of_nonneg_left total (nn x hx)
    simpa only [ok,not_false_eq_true,if_true] using (show w x*prob L (B x)≤w x*ε+w x by linarith only [one,mul_nonneg (nn x hx) ep])

/-- The main law is arbitrary on the current fibre. A main block outside
the untouched domain cannot create a path in the tested graph. -/
theorem joint_exceptional_balls {C : Type*} [DecidableEq C] {Ω : E→Type*} [∀i,Fintype (Ω i)]
    (L : Law Ω) (nn : ∀x∈U,0≤w x) (upper : Upper w U P D p) (pp : 0≤p)
    (bd : E→Finset F) (roots faces : Finset F) (inside : ∀i,bd i⊆roots)
    (aux : ∀i,Finset (Ω i)) {d k lam : ℕ} (hd : 0<d) (width : ∀i,(bd i).card≤d)
    {n : ℕ} (np : 1≤n) {A R B : ℝ} (ap : 0≤A) (rp : 0≤R) (bp : 0≤B)
    (mean : ∀f∈roots,p*((D∩star bd f).card:ℝ)≤A*Real.log n)
    (auxMean : ∀f,∑i∈star bd f,∑o∈aux i,L.p i o≤B*Real.log n)
    (copies : F→Finset C) (face : C→F) (projects : ∀f c,c∈copies f → face c=f)
    (cap : ∀f,(copies f).card≤lam) (edge : Fin 3→∀i,Ω i→Finset C)
    (edgeWidth : ∀a i o,(edge a i o).card≤d) (sgn : Fin 3→ℝ) (sign : ∀a,sgn a=1 ∨ sgn a = -1)
    {u : ℝ} (hu : 1≤u) (big : 96*d≤u^3)
    (means : ∀f c,c∈copies f → ∀a,degreeMean L (edge a) c≤2*u^4)
    (bad : (∀i,Ω i)→F→Prop) (witness : ∀y f,bad y f → Exceptional L copies edge sgn u y f) :
    jointMass w U L (fun x y=>∃e∈roots,k≤(faces.filter (fun f=>NearTwo bd ((P x∩D)∪sampled aux y) e f ∧ bad y f)).card)≤
      mass w U*(roots.card*((1+d*((2*k:ℕ)+(mainCap A R+B)*Real.log n))^(2*k)*
        (((3*lam:ℕ):ℝ)^k*Real.exp (-(k:ℝ)*u^2/(65536*d)))))+roots.card*(mass w U*(n:ℝ)^(-R)) := by
  have lp : 0≤Real.log n := Real.log_nonneg (by exact_mod_cast np)
  have cp := main_cap_nonneg ap rp
  let G (x : X) := ∀f,((((P x∩D)∩star bd f).card):ℝ)≤mainCap A R*Real.log n
  have capLaw := main_degree_cap nn upper pp bd roots inside np ap rp mean
  have exceptional : mass w (U.filter (fun x=>¬G x))≤roots.card*(mass w U*(n:ℝ)^(-R)) := by
    convert capLaw using 2
    ext x;simp [G]
  apply le_trans _ (add_le_add le_rfl exceptional)
  apply joint_good_bound L nn G _ (by positivity)
  intro x _ ok
  simpa only [add_mul] using fixed_exceptional_balls L (P x∩D) bd aux hd width (mul_nonneg cp lp) (mul_nonneg bp lp)
    ok auxMean copies face projects cap edge edgeWidth sgn sign hu big means bad witness roots faces (k:=k)

end DesignThresholds.Dependent
