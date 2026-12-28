module

public import DesignThresholds.RankOneGuard

@[expose] public section

/-! Rank-one parameter order: the auxiliary template and role tolerance
precede the fixed reserve, while the number of bundles can depend on the
smaller retirement budget. -/
noncomputable section
namespace DesignThresholds.RankOne

theorem prices (B q : ℕ) {σ γ C K w roles : ℝ} (sp : 0<σ) (gp : 0<γ)
    (cp : 0≤C) (kp : 0≤K) (wp : 0≤w) (rp : 0≤roles) :
    ∃ ν> (0:ℝ), ∃ θ > (0:ℝ), ∃ τ > (0:ℝ), θ≤γ/4 ∧ θ≤1/8 ∧
      ν+w*τ≤σ ∧ roles*(ν+C*τ)*K≤σ ∧
      ∀ χ > (0:ℝ),∃ M : ℕ,0<M ∧ 2*B*q≤M ∧ ∃ φ > (0:ℝ),
        2*θ+2*B*q*φ≤τ ∧ 2*q*φ+2*q*τ/M≤χ := by
  let k := roles*(1+C)*K
  have kn : 0≤k := by dsimp [k];positivity
  let τ := min (σ/(1+w)) (σ/(1+k))
  have tp : 0<τ := lt_min (div_pos sp (by positivity)) (div_pos sp (by positivity))
  let θ := min (τ/4) (min (γ/4) (1/8))
  have theta : 0<θ := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  refine ⟨τ,tp,θ,theta,τ,tp,(min_le_right ..).trans (min_le_left ..),(min_le_right ..).trans (min_le_right ..),?_,?_,?_⟩
  · have paid := (le_div_iff₀ (show 0<1+w by positivity)).mp (min_le_left (σ/(1+w)) (σ/(1+k)))
    change τ*(1+w)≤σ at paid
    linarith only [paid]
  · have paid := (le_div_iff₀ (show 0<1+k by positivity)).mp (min_le_right (σ/(1+w)) (σ/(1+k)))
    change τ*(1+k)≤σ at paid
    calc _ = τ*k := by dsimp only [k];ring
         _ ≤ σ := by linarith only [paid,tp]
  · intro χ xp
    obtain ⟨N,cap⟩ := exists_nat_ge (4*q*τ/χ)
    let M := max (2*B*q+1) N
    have mp : 0<M := lt_of_lt_of_le (Nat.zero_lt_succ _) (le_max_left ..)
    have den : (0:ℝ)<M := Nat.cast_pos.mpr mp
    have big : 4*q*τ≤χ*M := by
      rw [mul_comm χ _,←div_le_iff₀ xp];exact cap.trans (Nat.cast_le.mpr (le_max_right ..))
    let φ := min (τ/(4*(B+1)*(q+1))) (χ/(4*(q+1)))
    have fp : 0<φ := lt_min (div_pos tp (by positivity)) (div_pos xp (by positivity))
    have u : φ*(4*((B:ℝ)+1)*(q+1))≤τ :=
      (le_div_iff₀ (by positivity)).mp (min_le_left ..)
    have v : φ*(4*((q:ℝ)+1))≤χ := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
    refine ⟨M,mp,(Nat.le_succ _).trans (le_max_left ..),φ,fp,?_,?_⟩
    · have θt : θ≤τ/4 := min_le_left .. 
      have extra : 0≤φ*(4*((B:ℝ)+q+1)) := by positivity
      nlinarith only [θt,u,extra]
    · have div : 2*q*τ/M≤χ/2 := (div_le_iff₀ den).mpr (by linarith only [big])
      linarith only [v,div,fp]

end DesignThresholds.RankOne
