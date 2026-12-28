module

public import DesignThresholds.BulkExceptional
public import Mathlib.Combinatorics.Pigeonhole

@[expose] public section

/-! A witness copy and the kind of degree failure may depend on the sample.
The finite union over both choices costs at most (3λ)^k for k distinct faces. -/
noncomputable section
open Classical
namespace DesignThresholds.Bulk.Product
variable {E C F : Type*} [Fintype E] [DecidableEq E] [DecidableEq C] [DecidableEq F]
variable {Ω : E → Type*} [∀ i, Fintype (Ω i)] (L : Law Ω)

def Exceptional (copies : F → Finset C) (edge : Fin 3 → ∀ i, Ω i → Finset C)
    (sgn : Fin 3 → ℝ) (u : ℝ) (x : ∀ i, Ω i) (f : F) : Prop :=
  ∃ c ∈ copies f, ∃ a, u^3/8 ≤ sgn a*(degree (edge a) c x-degreeMean L (edge a) c)

theorem endpoints_cylinder (J : Finset E) (allowed : ∀ i, Finset (Ω i))
    (ends : Finset F) (copies : F → Finset C) (face : C → F)
    (projects : ∀ f ∈ ends, ∀ c ∈ copies f, face c = f)
    {lam : ℕ} (cap : ∀ f ∈ ends, (copies f).card ≤ lam)
    (edge : Fin 3 → ∀ i, Ω i → Finset C) {d : ℕ} (hd : 0 < d)
    (width : ∀ a i o, (edge a i o).card ≤ d)
    (few : J.card ≤ 2*ends.card) (sgn : Fin 3 → ℝ)
    (sign : ∀ a, sgn a = 1 ∨ sgn a = -1) {u : ℝ} (hu : 1 ≤ u) (big : 96*d ≤ u^3)
    (means : ∀ f ∈ ends, ∀ c ∈ copies f, ∀ a, degreeMean L (edge a) c ≤ 2*u^4) :
    prob L (fun x => cylinder J allowed x ∧ ∀ f ∈ ends, Exceptional L copies edge sgn u x f) ≤
      ((3*lam:ℕ):ℝ)^ends.card * (cylinderMass L J allowed * Real.exp (-(ends.card:ℝ)*u^2/(65536*d))) := by
  classical
  let choices (j : ends) := copies j.val ×ˢ (Finset.univ : Finset (Fin 3))
  let tests := Fintype.piFinset choices
  let bad (w : ends → C × Fin 3) (x : ∀ i, Ω i) := cylinder J allowed x ∧ ∀ j,
    u^3/8 ≤ sgn (w j).2*(degree (edge (w j).2) (w j).1 x-degreeMean L (edge (w j).2) (w j).1)
  have covered (x) (h : cylinder J allowed x ∧ ∀ f ∈ ends, Exceptional L copies edge sgn u x f) :
      ∃ w ∈ tests, bad w x := by
    have witness (j : ends) : ∃ v : C × Fin 3, v ∈ choices j ∧
        u^3/8 ≤ sgn v.2*(degree (edge v.2) v.1 x-degreeMean L (edge v.2) v.1) := by
      obtain ⟨c,hc,a,ha⟩ := h.2 j.val j.property
      exact ⟨(c,a),Finset.mem_product.mpr ⟨hc,Finset.mem_univ _⟩,ha⟩
    choose w hw hbad using witness
    exact ⟨w,Fintype.mem_piFinset.mpr hw,h.1,hbad⟩
  apply (prob_cover L tests _ bad covered).trans
  let T := cylinderMass L J allowed * Real.exp (-(ends.card:ℝ)*u^2/(65536*d))
  have per (w) (hw : w ∈ tests) : prob L (bad w) ≤ T := by
    have elig (j : ends) : (w j).1 ∈ copies j.val := (Finset.mem_product.mp (Fintype.mem_piFinset.mp hw j)).1
    obtain ⟨a,ha⟩ := Fintype.exists_le_card_fiber_of_nsmul_le_card (fun j : ends => (w j).2)
      (b := (ends.card:ℝ)/3) (by simp [nsmul_eq_mul]; linarith)
    let fiber := Finset.univ.filter (fun j : ends => (w j).2 = a)
    let G := fiber.image (fun j => (w j).1)
    have inj : Function.Injective (fun j => (w j).1) := by
      intro j j' he
      apply Subtype.ext
      exact (projects _ j.property _ (elig j)).symm.trans ((congrArg face he).trans (projects _ j'.property _ (elig j')))
    have cg : G.card = fiber.card := Finset.card_image_of_injective _ inj
    have bigG : ends.card ≤ 3*G.card := by
      change (ends.card:ℝ)/3 ≤ fiber.card at ha
      rw [cg]
      exact_mod_cast (show (ends.card:ℝ) ≤ 3*(fiber.card:ℝ) by linarith only [ha])
    have boundG : G.card ≤ ends.card := by
      rw [cg]
      simpa [fiber] using (Finset.card_le_card (Finset.filter_subset (fun j : ends => (w j).2 = a) Finset.univ))
    have budget : ∑ c ∈ G, degreeMean L (edge a) c ≤ 2*ends.card*u^4 := by
      apply (Finset.sum_le_sum (g := fun _ => 2*u^4) _).trans
      · simp only [Finset.sum_const,nsmul_eq_mul]
        calc (G.card:ℝ)*(2*u^4) ≤ (ends.card:ℝ)*(2*u^4) := by gcongr
             _ = _ := by ring
      · intro c hc
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hc
        exact means j.val j.property _ (elig j) a
    let matchBad (x : ∀ i, Ω i) := cylinder J allowed x ∧ ∀ c ∈ G,
      u^3/8 ≤ sgn a*(degree (edge a) c x-degreeMean L (edge a) c)
    have cover (x) (h : bad w x) : ∃ _t ∈ ({()} : Finset Unit), matchBad x := by
      refine ⟨(),by simp,h.1,?_⟩
      intro c hc
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hc
      simpa only [(Finset.mem_filter.mp hj).2] using h.2 j
    have le := prob_cover L {()} _ (fun _ => matchBad) cover
    simp only [Finset.sum_singleton] at le
    exact le.trans (exceptional_rate L J allowed (edge a) G hd (width a) bigG few (sign a) hu big budget)
  apply (Finset.sum_le_sum per).trans
  simp only [Finset.sum_const,nsmul_eq_mul]
  have ct : tests.card ≤ (3*lam)^ends.card := by
    change (Fintype.piFinset choices).card ≤ _
    rw [Fintype.card_piFinset]
    calc (∏ j : ends, (choices j).card) ≤ ∏ _j : ends, 3*lam := by
           apply Finset.prod_le_prod (fun j _ => ?_)
           simpa [choices,Nat.mul_comm] using Nat.mul_le_mul_left 3 (cap _ j.property)
         _ = _ := by simp
  have tnon : 0 ≤ T := mul_nonneg (Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun o _ => L.nonneg i o) (Real.exp_pos _).le
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ct) tnon

end DesignThresholds.Bulk.Product
