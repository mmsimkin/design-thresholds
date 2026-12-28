module

public import DesignThresholds.ClosingConstants
public import DesignThresholds.ClosedPreparation

@[expose] public section

/-! Ordered choices for the ordinary installation. The mask controls the
overload coefficient G. The two template and role densities are fixed
before the reserve tolerance τ, and the bundle limit is chosen after χ. -/
noncomputable section
namespace DesignThresholds.Cascade
open Finset Template.TopPlacement ReservePattern.OrdinaryDamage
open scoped Classical
variable {q h b : ℕ} (p : DynamicPlan q h b)

structure InstallationBudget (q h b : ℕ) (p : DynamicPlan q h b) (G ε ν ζ ξ low top : ℝ) where
  M : ℕ
  positive : 0<M
  limit : 2*p.retirementPrice*(q.choose (h+1))≤M
  failure : ℝ
  fp : 0<failure
  bounds : ∀ attempts failed retired : ℝ, failed≤failure →
    attempts≤(2*(h+2:ℕ)*p.lowerPrice)*ε+(2*p.retirementPrice)*failed →
    retired≤failed+attempts*(q.choose (h+1):ℝ)/M → ζ+G*(ν+attempts)+ξ≤low ∧ retired≤top

/-- The tolerance η for damage and the template's initial host tolerance
δ are known before choosing κ and μ. Every later external cutoff is a
positive number returned by a proved finite estimate. -/
theorem final_constants {γ δ κ₀ : ℝ} (gp : 0<γ) (dp : 0<δ) (kp : 0<κ₀) :
    ∃ κ > (0:ℝ),κ≤κ₀ ∧ (2:ℝ)^(h+1)*κ≤δ ∧ (2:ℝ)^h*κ≤γ^(h+1+1) ∧
    ∃ μ > (0:ℝ),∀ G : ℝ,0≤G →
    ∃ ε > (0:ℝ), ε≤δ ∧ ∃ ν > (0:ℝ), ∃ ρ > (0:ℝ), μ+ρ≤1 ∧ 2*ρ≤ε ∧ 2*ρ≤γ ∧
    ∀ τ maskTol : ℝ,0<τ → 0< maskTol →
    ∃ χ > (0:ℝ), ∃ ζ > (0:ℝ), ∃ ξ > (0:ℝ), ∃ low top : ℝ,
      ζ≤κ ∧ ζ≤ maskTol ∧ ζ<γ ∧ ζ≤ terminalBeta (h+1) (q-(h+1)) ρ ∧
      χ+ζ≤τ ∧ 2*μ+ζ+χ≤δ ∧ ζ+p.cap h*ε+2*μ≤γ ∧
      Archive.lowSum h κ*low+(h+1).factorial/(κ^h*χ)*top<1 ∧
      Nonempty (InstallationBudget q h b p G ε ν ζ ξ low top) := by
  let η := γ^(h+1+1)
  let K := (2:ℝ)^(h+1)
  have large : 0<K := by dsimp [K];positivity
  let κ := min κ₀ (min δ η/K)
  have kpos : 0<κ := lt_min kp (div_pos (lt_min dp (pow_pos gp _)) large)
  have kcap := (le_div_iff₀ large).mp (min_le_right .. : κ≤ min δ η/K)
  have lowK : K*κ≤ min δ η := by linarith only [kcap]
  have factor : (2:ℝ)^h≤K := by dsimp [K]; rw [pow_succ];linarith only [pow_pos (by norm_num : (0:ℝ)<2) h]
  let μ := min (1/8:ℝ) (min (γ/8) (δ/8))
  have mp : 0<μ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have m1 : μ≤1/8 := min_le_left ..
  have mγ : μ≤γ/8 := (min_le_right ..).trans (min_le_left ..)
  have mδ : μ≤δ/8 := (min_le_right ..).trans (min_le_right ..)
  refine ⟨κ,kpos,min_le_left ..,lowK.trans (min_le_left ..),
    (mul_le_mul_of_nonneg_right factor kpos.le).trans (lowK.trans (min_le_right ..)),μ,mp,?_⟩
  intro G g
  obtain ⟨low,lp,bound⟩ := Archive.scalars h kpos
  have lpn : 0≤p.lowerPrice := (show 0≤p.ticketCap from mul_nonneg (Nat.cast_nonneg _)
    (sum_nonneg (fun i _ => (p.capPos i).le))).trans (le_max_left ..)
  have rpn : 0≤p.retirementPrice := by unfold DynamicPlan.retirementPrice; positivity
  obtain ⟨small,sp,afford⟩ := installation_constants (T:=2*(h+2:ℕ)*p.lowerPrice)
    (U:=2*p.retirementPrice) (d:=(q.choose (h+1):ℝ)) lp g (by positivity) (by positivity) (by positivity)
  let ε := min small (min δ (γ/(4*(p.cap h+1))))
  have den : 0<4*(p.cap h+1) := by have := p.capPos h; positivity
  have ep : 0<ε := lt_min sp (lt_min dp (div_pos gp den))
  have ec : ε*(4*(p.cap h+1))≤γ := (le_div_iff₀ den).mp ((min_le_right ..).trans (min_le_right ..))
  let ρ := min (1/8:ℝ) (min (ε/2) (γ/2))
  have rp : 0<ρ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  refine ⟨ε,ep,(min_le_right ..).trans (min_le_left ..),small,sp,ρ,rp,
    by linarith only [m1,show ρ≤1/8 from min_le_left ..],by linarith only [show ρ≤ε/2 from (min_le_right ..).trans (min_le_left ..)],
    by linarith only [show ρ≤γ/2 from (min_le_right ..).trans (min_le_right ..)],?_⟩
  intro τ maskTol tp zp
  let χ := min (τ/2) (δ/4)
  have cp : 0<χ := lt_min (by positivity) (by positivity)
  obtain ⟨top,tpos,total⟩ := bound χ cp
  obtain ⟨M₀,many⟩ := afford top tpos
  obtain ⟨M₁,limit⟩ := exists_nat_ge (2*p.retirementPrice*(q.choose (h+1)))
  let M := max 1 (max M₀ M₁)
  have enough : 2*p.retirementPrice*(q.choose (h+1))≤M :=
    limit.trans (Nat.cast_le.mpr ((le_max_right ..).trans (le_max_right ..)))
  obtain ⟨φ,fp,usable⟩ := many M ((le_max_left ..).trans (le_max_right ..))
  let ζ := min κ (min maskTol (min (terminalBeta (h+1) (q-(h+1)) ρ) (min χ (min (γ/4) (low/4))))) 
  have zp' : 0<ζ := lt_min kpos (lt_min zp (lt_min (terminalBeta_pos rp) (lt_min cp (lt_min (by positivity) (by positivity)))))
  have zm : ζ≤ maskTol := (min_le_right ..).trans (min_le_left ..)
  have zb : ζ≤ terminalBeta (h+1) (q-(h+1)) ρ := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have zc : ζ≤ min χ (min (γ/4) (low/4)) := (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
  have zχ : ζ≤χ := zc.trans (min_le_left ..)
  have zγ := zc.trans ((min_le_right ..).trans (min_le_left ..)) 
  have zlow := zc.trans ((min_le_right ..).trans (min_le_right ..))
  refine ⟨χ,cp,ζ,zp',low/4,by positivity,low,top,min_le_left ..,zm,by linarith only [gp,zγ],zb,
    by linarith only [zχ,show χ≤τ/2 from min_le_left ..],by linarith only [mδ,zχ,show χ≤δ/4 from min_le_right ..,dp],
    by nlinarith only [ec,ep,mγ,zγ,gp],total,?_⟩
  exact ⟨⟨M,show 1≤M from le_max_left ..,enough,φ,fp,usable ε small ζ (low/4) (min_le_left ..) le_rfl (by linarith only [zlow])⟩⟩

end DesignThresholds.Cascade
