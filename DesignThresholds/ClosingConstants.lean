module

public import DesignThresholds.EmptyBudget
public import DesignThresholds.InstallAccounting

@[expose] public section

/-! The order of constants in the §8 cascade. The tolerances for template
density and role requests must precede the reserve and retirement densities. -/
noncomputable section
namespace DesignThresholds.Cascade

/-- Tε+Uf is the normalized attempt budget. Here f is the normalized
failure budget and d is the number of root faces per attempt. Select ε and ν
before the permitted retirement contribution, then select the bundle limit. -/
theorem installation_constants {low G T U d : ℝ} (lp : 0<low) (g : 0≤G) (tc : 0≤T)
    (uc : 0≤U) (dc : 0≤d) :
    ∃ small > (0:ℝ), ∀ top > (0:ℝ), ∃ M₀ : ℕ, ∀ M≥M₀, ∃ φ > (0:ℝ),
    ∀ ε ν ζ ξ : ℝ, ε ≤ small → ν ≤ small → ζ+ξ≤low/2 →
    ∀ attempts failed retired : ℝ, failed≤φ → attempts≤T*ε+U*failed →
      retired≤failed+attempts*d/M → ζ+G*(ν+attempts)+ξ≤low ∧ retired≤top := by
  let small := low/(8*(G+1)*(T+1))
  have sp : 0<small := div_pos lp (by positivity)
  have slack : 8*(G+1)*(T+1)*small=low := by dsimp only [small]; field_simp
  refine ⟨small,sp,?_⟩
  intro top tp
  obtain ⟨N,big⟩ := exists_nat_ge (2*((T*small+1)*d)/top)
  refine ⟨max N 1,?_⟩
  intro M enough
  let φ := min (top/2) (min (1/(U+1)) (low/(8*(G+1)*(U+1))))
  have fp : 0<φ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨φ,fp,?_⟩
  intro ε ν ζ ξ es vs zs attempts failed retired fs as rs
  have ftop := fs.trans (min_le_left .. : φ≤top/2)
  have fU := (le_div_iff₀ (show 0<U+1 by positivity)).mp (fs.trans ((min_le_right ..).trans (min_le_left ..)))
  have actual := (le_div_iff₀ (show 0<8*(G+1)*(U+1) by positivity)).mp
    (fs.trans ((min_le_right ..).trans (min_le_right ..)) : failed≤low/(8*(G+1)*(U+1)))
  have cap : U*failed≤1 := by
    by_cases pos : 0≤failed
    · linarith only [fU,pos]
    · linarith only [mul_nonpos_of_nonneg_of_nonpos uc (le_of_not_ge pos)]
  have fCharge : 8*G*(U*failed)≤low := by
    by_cases pos : 0≤failed
    · nlinarith only [actual,mul_nonneg (show 0≤8*(G+U+1) by linarith) pos]
    · nlinarith only [mul_nonpos_of_nonneg_of_nonpos (show 0≤8*G*U by positivity) (le_of_not_ge pos),lp]
  have mp : 0<(M:ℝ) := Nat.cast_pos.mpr ((le_max_right N 1).trans enough)
  have largeM := (div_le_iff₀ tp).mp (big.trans (Nat.cast_le.mpr ((le_max_left ..).trans enough)))
  constructor
  · have stage : ν+attempts≤(1+T)*small+U*failed := by
      linarith only [vs,as,mul_le_mul_of_nonneg_left es tc]
    have sc : 8*G*((1+T)*small)≤low := by
      nlinarith only [slack,mul_nonneg (show 0≤8*(T+1) by positivity) sp.le]
    linarith only [lp,zs,sc,fCharge,mul_le_mul_of_nonneg_left stage g]
  · have a : attempts≤T*small+1 := by linarith only [as,cap,mul_le_mul_of_nonneg_left es tc]
    have divide : attempts*d/M≤top/2 := by
      rw [div_le_iff₀ mp]
      linarith only [mul_le_mul_of_nonneg_right a dc,largeM]
    linarith only [rs,ftop,divide]

/-- Normalize the actual two conclusions of the generation/retirement
ledger, using n^r as the same denominator in all three counts. -/
theorem normalize_account {n q h b M k : ℕ} {p : Template.TopPlacement.DynamicPlan q h b}
    {original Y blocks : Finset (Template.TopPlacement.Site n)} {ε : ℝ}
    {s : Template.TopPlacement.Snapshot p original Y blocks ε} {W : Type*}
    (a : Template.TopPlacement.Snapshot.Account s k M W) (ep : 0≤ε) (np : 0<n) (mp : 0<M)
    (limit : 2*p.retirementPrice*(q.choose (h+1))≤M) :
    let scale := (n:ℝ)^(h+1)
    let attempts := (a.log.attempts.card:ℝ)/scale
    let failed := (a.log.failed.card:ℝ)/scale
    let retired := (a.retired.card:ℝ)/scale
    retired≤failed+attempts*(q.choose (h+1):ℝ)/M ∧
    attempts≤(2*(h+2:ℕ)*p.lowerPrice)*ε+(2*p.retirementPrice)*failed := by
  obtain ⟨ret,attempt⟩ := a.attempt_budget ep mp limit
  have sc : 0<(n:ℝ)^(h+1) := pow_pos (Nat.cast_pos.mpr np) _
  have mr : 0<(M:ℝ) := Nat.cast_pos.mpr mp
  dsimp only
  constructor
  · apply (div_le_div_of_nonneg_right ret sc.le).trans_eq
    field_simp
  · apply (div_le_div_of_nonneg_right attempt sc.le).trans_eq
    push_cast
    field_simp

end DesignThresholds.Cascade
