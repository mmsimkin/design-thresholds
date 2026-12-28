module

public import DesignThresholds.ClosureRepair
public import DesignThresholds.CommonRealization

@[expose] public section

/-! Initialize the calibrated dynamic template on the reserve of the same
physical mask used for role preparation, before the first closure. -/
noncomputable section
namespace DesignThresholds.ReservePattern.OrdinaryDamage
open Finset Filter Cascade Template.TopPlacement
open scoped Classical

theorem choose_damage {q h n : ℕ} (rq : h+1≤q) (rn : h+1≤n) (H F : Finset (LowerSet n)) (ρ : ℝ) :
    ∃ D : OrdinaryDamage q h n,D.H=H ∧ D.defects=F ∧ D.ρ=ρ := by
  obtain ⟨R,_,size⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin q))) (by simpa using! rq)
  obtain ⟨ord,labels⟩ := ordinary_root_orders R size rn
  exact ⟨⟨R,size,ord,labels,H,F,ρ⟩,rfl,rfl,rfl⟩

theorem fixed_bans {n q h lam : ℕ} {O : Set (LowerSet n)} {m : LowerSet n→ℕ}
    {Z mask : Finset (LowerSet n)} {ζ μ : ℝ}
    (host : Robust.Instance (ordinary n) {univ} q (h+1) lam n ζ O m Z)
    (sparse : ∀ S∈ordinary n h,(degree mask S:ℝ)≤2*μ*n) (S : LowerSet n) (rk : S.card=h) :
    (degree (mask∪Robust.defects O (ordinary n (h+1)) m lam) S:ℝ)≤(2*μ+ζ)*n := by
  let F := Robust.defects O (ordinary n (h+1)) m lam
  have cap : (degree (mask∪F) S:ℝ)≤degree mask S+degree F S := by
    unfold degree;rw [filter_union];exact_mod_cast card_union_le ..
  have a := sparse S (mem_ordinary.mpr rk)
  have d := host.sparse S (mem_ordinary.mpr (by simpa using rk))
  change (degree F S:ℝ)≤_ at d
  linarith only [a,d,cap]

/-- The initialized snapshot and the first archive use the identical good
complex, reserve and fixed prohibitions. The density of the input defects
may be chosen after the mask and the reserve. -/
theorem mask_template (q h : ℕ) (rq : h+1<q) :
    ∃ b : ℕ,1≤b ∧ ∃ p : DynamicPlan q h b, ∃ δ > (0:ℝ),δ≤p.tolerance ∧
    ∀ ε > (0:ℝ), ε≤δ → ∀ᶠ n : ℕ in atTop,p.order≤n ∧ 1≤ε*n ∧
    ∀ (D : OrdinaryDamage q h n) (lam : ℕ) (ζ μ ρ : ℝ) (O : Set (LowerSet n)) (m : LowerSet n→ℕ)
      (Z mask : Finset (LowerSet n)), Robust.Instance (ordinary n) {univ} q (h+1) lam n ζ O m Z →
      D.H⊆ordinary n (h+1) → D.defects=Robust.defects O (ordinary n (h+1)) m lam →
      let X := D.H∩Switch.plus (h+1) O m lam
      Disjoint X mask → (∀ S∈ordinary n h,(degree mask S:ℝ)≤2*μ*n ∧ (degree X S:ℝ)≤2*ρ*n) →
      0≤μ → 2*ρ≤ε → 2*μ+ζ≤δ →
      ∃ Y blocks : Finset (LowerSet n),∃ snap : Snapshot p X Y blocks ε,
        snap.good=liveComplex h (initialHoles (ordinary n) O (h+1)) ∧
        snap.X=D.remaining (initialHoles (ordinary n) O (h+1)) ∅ ∧ snap.forbidden=mask∪D.defects := by
  obtain ⟨b,hb,p,δ,dp,room,initService⟩ := ordinary_dynamic_service q h rq
  refine ⟨b,hb,p,δ,dp,room,?_⟩
  intro ε ep es
  filter_upwards [initService ε ep es] with n initial
  refine ⟨initial.1,initial.2.1,?_⟩
  intro D lam ζ μ ρ O m Z mask host rank defects X apart sparse mp cost base
  let F := mask∪D.defects
  have ng (S : LowerSet n) (sz : S.card<h) (hs : S∈O) :
      ((univ.filter (fun v => v∉S ∧ insert v S∉O)).card:ℝ)≤(2*μ+ζ)*n := by
    have raw := host.extensions S hs (by omega) univ (mem_singleton_self _)
    have eq : Robust.missing O (ordinary n) S univ = univ.filter (fun v => v∉S ∧ insert v S∉O) := by
      ext v; by_cases ht : v∈S <;> simp [Robust.missing,ht]
    rw [eq] at raw
    exact raw.trans (mul_le_mul_of_nonneg_right (by linarith only [mp]) (Nat.cast_nonneg _))
  have out : Disjoint X F := disjoint_union_right.mpr ⟨apart,disjoint_left.mpr (fun S hS hm =>
    (mem_filter.mp (defects ▸ hm)).2.2 (mem_filter.mp (mem_inter.mp hS).2).2.2)⟩
  obtain ⟨Y,blocks,st⟩ := initial.2.2 (fun S => S∈O) host.empty_good host.downward (2*μ+ζ) base ng X F
    (inter_subset_left.trans rank) out (fun S hs I sub small => by
      obtain ⟨rk,good,_⟩ := mem_filter.mp (mem_inter.mp hs).2
      exact good I (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => by
        have size := mem_ordinary.mp rk;rw [eq,size] at small;omega⟩))
    (fun S sz => ((sparse S (mem_ordinary.mpr sz)).2).trans (mul_le_mul_of_nonneg_right cost (Nat.cast_nonneg _)))
    (fun S sz _ => by simpa only [F,defects] using fixed_bans host (fun S hs => (sparse S hs).1) S sz)
  refine ⟨Y,blocks,⟨X,F,(fun S => S∈O),st.some⟩,funext (fun S => propext (live_initial host S).symm),?_,rfl⟩
  have eq := D.remaining_eq host rank defects ∅ ∅
  simpa [X,Survives] using eq.symm

end DesignThresholds.ReservePattern.OrdinaryDamage
