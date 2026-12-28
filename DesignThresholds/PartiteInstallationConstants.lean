module

public import DesignThresholds.PartiteTicketPrices
public import DesignThresholds.ClosingConstants
public import DesignThresholds.ClosedPreparation

@[expose] public section

/-! Uniform constants for the physical partite cascade. The reserve density
is chosen after the static template returns its input threshold. -/
noncomputable section
namespace DesignThresholds.PartiteLift
open Cascade ReservePattern.OrdinaryDamage
open scoped Classical
variable {q h mult : ℕ} (p : PlacementPlan q h mult)

structure InstallationBudget (p : PlacementPlan q h mult) (G ε ν ζ ξ low top : ℝ) where
  M : ℕ
  positive : 0<M
  limit : 2*p.retPrice*(q.choose (h+1))≤M
  failure : ℝ
  fp : 0<failure
  bounds : ∀ attempts failed retired : ℝ, failed≤failure →
    attempts≤2*p.basePrice*ε+2*p.retPrice*failed →
    retired≤failed+attempts*(q.choose (h+1):ℝ)/M →
      q*2^q*ζ+G*(ν+attempts)+ξ≤low ∧ retired≤top

theorem installation_calibration {γ κ₀ : ℝ} (gp : 0<γ) (kp : 0<κ₀) :
    ∃ κ > (0:ℝ),κ≤κ₀ ∧ (2:ℝ)^h*κ≤p.δ ∧ (2:ℝ)^h*κ≤γ^(h+1+1) ∧
    ∃ μ > (0:ℝ), μ<1 ∧ ∀ G : ℝ,0≤G →
    ∃ ε > (0:ℝ), ε≤p.ε ∧ ∃ ν > (0:ℝ), ∀ θ > (0:ℝ),
    ∃ ρ > (0:ℝ), μ+ρ≤1 ∧ 2*q*ρ≤θ ∧ 2*q*ρ≤γ ∧
    ∀ τ maskTol : ℝ,0<τ → 0< maskTol →
    ∃ χ > (0:ℝ), ∃ ζ > (0:ℝ), ∃ ξ > (0:ℝ), ∃ low top : ℝ,
      q*ζ≤κ ∧ ζ≤ maskTol ∧ ζ<γ ∧ ζ≤terminalBeta (h+1) (q-(h+1)) ρ ∧
      χ+ζ≤τ ∧ 2*q*μ+ζ+χ≤p.δ ∧ ζ+(p.A+p.absL h)*ε+2*q*μ≤γ ∧
      Archive.lowSum h κ*low+(h+1).factorial/(κ^h*χ)*top<1 ∧
      Nonempty (InstallationBudget p G ε ν ζ ξ low top) := by
  let η := γ^(h+1+1)
  let K := (2:ℝ)^h
  have Kp : 0<K := by dsimp [K]; positivity
  let κ := min κ₀ (min p.δ η/K)
  have kpos : 0<κ := lt_min kp (div_pos (lt_min p.δpos (pow_pos gp _)) Kp)
  have kcap : K*κ≤ min p.δ η := by
    rw [mul_comm];exact (le_div_iff₀ Kp).mp (min_le_right ..)
  let den := 8*((q:ℝ)+1)
  have dpos : 0<den := by dsimp [den]; positivity
  let μ := min (1/8:ℝ) (min γ p.δ/den)
  have mp : 0<μ := lt_min (by norm_num) (div_pos (lt_min gp p.δpos) dpos)
  have m1 : μ≤1/8 := min_le_left ..
  have m4 : 8*(q:ℝ)*μ≤ min γ p.δ := by
    have b := (le_div_iff₀ dpos).mp (min_le_right .. : μ≤ min γ p.δ/den)
    dsimp only [den] at b
    linarith only [b,mp]
  refine ⟨κ,kpos,min_le_left ..,kcap.trans (min_le_left ..),kcap.trans (min_le_right ..),
    μ,mp,by linarith only [m1],?_⟩
  intro G gn
  obtain ⟨low,lp,afterLow⟩ := Archive.scalars h kpos
  have b0 : 0≤p.basePrice := by unfold PlacementPlan.basePrice;apply mul_nonneg (by positivity) p.low_nonneg
  obtain ⟨small,sp,afterTop⟩ := installation_constants (T:=2*p.basePrice) (U:=2*p.retPrice)
    (d:=(q.choose (h+1):ℝ)) lp gn (by positivity) (mul_nonneg (by norm_num) p.ret_nonneg) (Nat.cast_nonneg _)
  let width := p.A+p.absL h
  have wn : 0≤width := add_nonneg p.a0 (p.absorbers.placement.positive _).le
  let ε := min small (min p.ε (γ/(4*(width+1))))
  have wp : 0<4*(width+1) := by positivity
  have ep : 0<ε := lt_min sp (lt_min p.εpos (div_pos gp wp))
  have ec := (le_div_iff₀ wp).mp (show ε≤γ/(4*(width+1)) from (min_le_right ..).trans (min_le_right ..))
  refine ⟨ε,ep,(min_le_right ..).trans (min_le_left ..),small,sp,?_⟩
  intro θ θp
  let ρ := min (1/8:ℝ) (min θ γ/den)
  have rp : 0<ρ := lt_min (by norm_num) (div_pos (lt_min θp gp) dpos)
  have rr : 2*(q:ℝ)*ρ≤ min θ γ := by
    have b := (le_div_iff₀ dpos).mp (min_le_right .. : ρ≤ min θ γ/den)
    dsimp only [den] at b
    linarith only [b,rp,mul_nonneg (Nat.cast_nonneg q) rp.le]
  refine ⟨ρ,rp,by linarith only [m1,show ρ≤1/8 from min_le_left ..],rr.trans (min_le_left ..),rr.trans (min_le_right ..),?_⟩
  intro τ maskTol tp mt
  let χ := min (τ/2) (p.δ/4)
  have χp : 0<χ := lt_min (by positivity) (div_pos p.δpos (by norm_num))
  obtain ⟨top,tpos,affordable⟩ := afterLow χ χp
  obtain ⟨M₀,many⟩ := afterTop top tpos
  obtain ⟨M₁,limit⟩ := exists_nat_ge (2*p.retPrice*(q.choose (h+1)))
  let M := max 1 (max M₀ M₁)
  have enough : 2*p.retPrice*(q.choose (h+1))≤M :=
    limit.trans (Nat.cast_le.mpr ((le_max_right ..).trans (le_max_right ..)))
  obtain ⟨φ,fp,usable⟩ := many M ((le_max_left ..).trans (le_max_right ..))
  let H := (q:ℝ)*2^q
  have hn : 0≤H := by dsimp [H]; positivity
  have hp : 0<4*(H+1) := by positivity
  let ζ := min (κ/((q:ℝ)+1)) (min maskTol (min (terminalBeta (h+1) (q-(h+1)) ρ) (min χ (min (γ/4) (low/(4*(H+1)))))))
  have zp : 0<ζ := lt_min (div_pos kpos (by positivity))
    (lt_min mt (lt_min (terminalBeta_pos rp) (lt_min χp (lt_min (by positivity) (div_pos lp hp)))))
  have qz : q*ζ≤κ := by
    have b := (le_div_iff₀ (by positivity : 0<(q:ℝ)+1)).mp (min_le_left .. : ζ≤κ/((q:ℝ)+1))
    linarith only [b,zp]
  have zc : ζ≤ min χ (min (γ/4) (low/(4*(H+1)))) := (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
  have zχ := zc.trans (min_le_left ..)
  have zγ := zc.trans ((min_le_right ..).trans (min_le_left ..))
  have zl := (le_div_iff₀ hp).mp (zc.trans ((min_le_right ..).trans (min_le_right ..)))
  refine ⟨χ,χp,ζ,zp,low/4,by positivity,low,top,qz,(min_le_right ..).trans (min_le_left ..),
    by linarith only [zγ,gp],(min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)),
    by linarith only [zχ,show χ≤τ/2 from min_le_left ..],
    by linarith only [zχ,show χ≤p.δ/4 from min_le_right ..,m4.trans (min_le_right ..),p.δpos],
    ?_,affordable,?_⟩
  · change ζ+width*ε+2*q*μ≤γ
    linarith only [ec,ep,zγ,m4.trans (min_le_left ..),gp]
  · exact ⟨⟨M,show 1≤M from le_max_left ..,enough,φ,fp,usable ε small (H*ζ) (low/4) (min_le_left ..) le_rfl
      (by linarith only [zl,zp])⟩⟩

end DesignThresholds.PartiteLift
