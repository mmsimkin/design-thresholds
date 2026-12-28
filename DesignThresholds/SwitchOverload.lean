module

public import DesignThresholds.SwitchHistory
public import DesignThresholds.SwitchRoleHost

@[expose] public section

/-! The overload budgets and available-placement test for the actual role history. -/
noncomputable section
namespace DesignThresholds.Switch.RoleHistory
open Finset Shared
open scoped Classical
variable {q r n : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Zero A]
variable {sw : Pattern q r A} {host : Finset (Finset (Fin n))} {H : Finset (Role sw × Finset (Fin n))} {N : ℕ} {D ν C : ℝ}
variable {p : RoleDraw sw host H N D ν C}

/-- Overload counting uses only ranks and physical history bounds. The test
pool may consist of ordinary sets, transversals, or all sets of rank h. -/
theorem overloaded_on {V : Type} [DecidableEq V] {host : Finset (Finset V)} {H : Finset (Role sw × Finset V)}
    {p : Prepared univ (powersetCard r) host H N D ν C} (s : PhysicalHistory p n) {B σ : ℝ} (hD : 0≤D) (hC : 0≤C) (hν : 0≤ν)
    (hrank : ∀ t∈host,t.card=q) (hN : (N:ℝ)≤(n:ℝ)^r) (cap : D≤B*(n:ℝ)^(q-r))
    (hσ : 0<σ) (hn : 0<n) (rq : r≤q) (h : ℕ) (level : h≤r) (test : Finset (Finset V)) (sizes : ∀e∈test,e.card=h) :
    let CU := ((freshFaces q r A).card:ℝ)+1
    let CV := (Fintype.card (Role sw):ℝ)*(C+1)*B
    (((Overload.heavy test s.used (σ*(n:ℝ)^(r-h))) ∪
      Overload.heavy test s.lost (σ*(n:ℝ)^(q-h))).card:ℝ) ≤
      ((CU*(r.choose h)+CV*(q.choose h))/σ)*(ν+s.visits.length/(n:ℝ)^r)*(n:ℝ)^h := by
  intro CU CV
  have ranks := ranks_on s hrank
  apply Overload.overloaded_sets test s.used s.lost hσ hn level rq
    sizes ranks.1 ranks.2
  · have raw := (ServiceTrace.global s (fun _ _ => card_image_le (f:=fun e=>e.image _) (s:=freshFaces q r A)) hD hC).1
    change _ ≤ (((freshFaces q r A).card:ℝ)+1)*(ν*(n:ℝ)^r+s.visits.length)
    nlinarith only [raw,mul_le_mul_of_nonneg_left hN hν,
      mul_nonneg (Nat.cast_nonneg (freshFaces q r A).card) (mul_nonneg hν (pow_nonneg (Nat.cast_nonneg n) r)),
      Nat.cast_nonneg (α:=ℝ) s.visits.length]
  · have raw := (ServiceTrace.global s (fun _ _ => card_image_le (f:=fun e=>e.image _) (s:=freshFaces q r A)) hD hC).2
    let k := (s.visits.length:ℝ)
    let b := (Fintype.card (Role sw):ℝ)
    have price : ν*N+C*k≤(C+1)*(ν*(n:ℝ)^r+k) := by
      nlinarith only [mul_le_mul_of_nonneg_left hN hν,
        mul_nonneg hC (mul_nonneg hν (pow_nonneg (Nat.cast_nonneg n) r)),Nat.cast_nonneg (α:=ℝ) s.visits.length]
    have bound := mul_le_mul price cap hD (mul_nonneg (by linarith only [hC] : 0≤C+1) (by dsimp [k]; positivity))
    have full := mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (Fintype.card (Role sw)) (α:=ℝ))
    dsimp only [CV,k,b] at *
    linarith only [raw,full]

theorem overloaded (s : RoleHistory p) {B σ : ℝ} (hD : 0≤D) (hC : 0≤C) (hν : 0≤ν)
    (hrank : ∀ t∈host,t.card=q) (hN : (N:ℝ)≤(n:ℝ)^r) (cap : D≤B*(n:ℝ)^(q-r))
    (hσ : 0<σ) (hn : 0<n) (rq : r≤q) (h : ℕ) (level : h≤r) :
    let CU := ((freshFaces q r A).card:ℝ)+1
    let CV := (Fintype.card (Role sw):ℝ)*(C+1)*B
    (((Overload.heavy (ordinary n h) s.used (σ*(n:ℝ)^(r-h))) ∪
      Overload.heavy (ordinary n h) s.lost (σ*(n:ℝ)^(q-h))).card:ℝ) ≤
      ((CU*(r.choose h)+CV*(q.choose h))/σ)*(ν+s.visits.length/(n:ℝ)^r)*(n:ℝ)^h := by
  exact overloaded_on s hD hC hν hrank hN cap hσ hn rq h level (ordinary n h) (fun _ hx=>mem_ordinary.mp hx)

/-- In the common coloured mask every placement in the reduced supply
really can advance every service, and its W avoids the whole historical record. -/
theorem usable (sw : Pattern q r A) (hr : 0<r) {c : ℝ} (hc : 0<c) :
    ∃ σ : ℝ,0<σ ∧ ∀ n (good Z : Finset (Finset (Fin n))) (x : Finset (Fin n)→Mask.Outcome (Mask.Palette q r))
      (H : Finset (Role sw × Finset (Fin n))) (N : ℕ) (D ν C : ℝ)
      (p : RoleDraw sw (Mask.ordinaryHost q r good Z x) H N D ν C) (s : RoleHistory p)
      (g : Fin q ↪ Fin n) (pool : Finset (Fresh q A→Fin n)),
      (∀ f∈pool,f∈uncoloured sw g good Z ∧ Mask.coloredPlacement g f x) →
      c*(n:ℝ)^Fintype.card (Fresh q A) ≤ pool.card →
      (∀ S⊆univ.map g,S.card<r → (degree s.used S:ℝ)≤σ*(n:ℝ)^(r-S.card) ∧
        (degree s.lost S:ℝ)≤σ*(n:ℝ)^(q-S.card)) →
      c/2*(n:ℝ)^Fintype.card (Fresh q A) ≤
        (available sw g pool s.used (fun i => Pruning.support (s.current i))).card := by
  obtain ⟨σ,hσ,work⟩ := usable_placements sw hr hc
  refine ⟨σ,hσ,?_⟩
  intro n good Z x H N D ν C p s g pool certified supply rootSafe
  have rank (B) (h:B∈Mask.ordinaryHost q r good Z x) := mem_ordinary.mp (mem_filter.mp h).1
  exact work n g pool _ _ _ supply (fun f hf i =>
    Mask.role_in_host sw hr g good Z x (certified f hf).1 (certified f hf).2 i)
    (s.ranks rank).1 rank rootSafe

end DesignThresholds.Switch.RoleHistory
