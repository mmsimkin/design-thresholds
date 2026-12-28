module

public import DesignThresholds.WindowScale

@[expose] public section

/-! Normalizers for the number of face tuples, the deletion of common
extensions and the probability of no sampled shared block. -/
noncomputable section
namespace DesignThresholds.Process
open Filter Asymptotics
open scoped Topology

theorem choose_normalizer (z : ℕ→ℕ) {r : ℕ} (hr : 1≤r) {a : ℝ} (ap : 0<a)
    (zscale : Tendsto (fun n : ℕ=>(z n:ℝ)/(n:ℝ)^r) atTop (𝓝 a)) (j : ℕ) :
    Tendsto (fun n : ℕ=>((z n).choose j:ℝ)/((n:ℝ)^r)^j) atTop (𝓝 (a^j/j.factorial)) := by
  have large : Tendsto z atTop atTop := by
    have t := zscale.pos_mul_atTop ap ((tendsto_pow_atTop (α:=ℝ) (n:=r) (by omega)).comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
    have t' : Tendsto (fun n=>(z n:ℝ)) atTop atTop := by
      apply t.congr'
      filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
      have nz : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
      exact div_mul_cancel₀ _ (pow_ne_zero _ nz)
    rw [tendsto_atTop] at t' ⊢
    intro n;simpa using t' (n:ℝ)
  have choose := (isEquivalent_iff_tendsto_one (v:=fun n : ℕ=>(n:ℝ)^j/j.factorial)
    ((eventually_ge_atTop (1:ℕ)).mono fun n hn=>by
      have : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
      positivity)).mp (isEquivalent_choose j)
  have t := ((choose.comp large).mul (zscale.pow j)).div_const (j.factorial:ℝ)
  simp only [one_mul] at t
  apply t.congr'
  filter_upwards [large.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with n zl nl
  have zp : 0<(z n:ℝ) := by exact_mod_cast (show 0<z n by omega)
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  dsimp only [Function.comp_apply,Pi.div_apply]
  rw [div_pow];field_simp [zp.ne',np.ne']

theorem ordinary_faces_limit (r : ℕ) :
    Tendsto (fun n : ℕ=>((ordinary n r).card:ℝ)/(n:ℝ)^r) atTop (𝓝 (1/(r.factorial:ℝ))) := by
  have c := (isEquivalent_iff_tendsto_one (v:=fun n : ℕ=>(n:ℝ)^r/r.factorial)
    ((eventually_ge_atTop (1:ℕ)).mono fun n hn=>by
      have : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
      positivity)).mp (isEquivalent_choose r)
  apply (c.div_const (r.factorial:ℝ)).congr
  intro n
  simp only [Pi.div_apply,card_ordinary]
  field_simp

theorem partite_faces_limit (q r : ℕ) :
    Tendsto (fun n : ℕ=>((partite q n r).card:ℝ)/(n:ℝ)^r) atTop (𝓝 (q.choose r:ℝ)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  simp [card_partite,np.ne']

theorem trimmed_count {D : ℕ→ℕ} {s : ℕ} {c A : ℝ} (cp : 0≤c)
    (low : ∀ᶠ n : ℕ in atTop,(n:ℝ)^s-A*(n:ℝ)^(s-1) ≤ c*D n) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop,(n:ℝ)^s-(A+c*j)*(n:ℝ)^(s-1)≤c*((D n-j*n^(s-1):ℕ):ℝ) := by
  filter_upwards [low] with n h
  have cnt : D n≤D n-j*n^(s-1)+j*n^(s-1) := by omega
  have cast : (D n:ℝ)≤(D n-j*n^(s-1):ℕ)+j*(n:ℝ)^(s-1) := by exact_mod_cast cnt
  nlinarith only [h,mul_le_mul_of_nonneg_left cast cp]

theorem shared_avoidance {r s : ℕ} (hs : 1≤s) (k j : ℕ) (c x : ℝ) (cp : 0<c)
    (valid : ∀ᶠ n : ℕ in atTop,0≤windowRate s r k c x n ∧ windowRate s r k c x n≤1) :
    Tendsto (fun n : ℕ=>(1-windowRate s r k c x n)^(j*n^(s-1))) atTop (𝓝 1) := by
  let p := windowRate s r k c x
  have l := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have l' : Tendsto (fun n : ℕ=>Real.log n/n) atTop (𝓝 0) := by
    simpa only [Function.comp_def,one_mul,add_zero,pow_one] using l
  have t := ((window_relative r k x).mul l').const_mul ((j:ℝ)*c)
  simp only [mul_zero] at t
  have rare : Tendsto (fun n : ℕ=>(j*n^(s-1):ℕ)*p n) atTop (𝓝 0) := by
    apply t.congr'
    have lg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    filter_upwards [lg.eventually_gt_atTop 0,eventually_ge_atTop (1:ℕ)] with n pos hn
    change 0<Real.log n at pos
    have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    dsimp only [p,windowRate];push_cast
    rw [show (n:ℝ)^s=(n:ℝ)^(s-1)*n by rw [←pow_succ,show s-1+1=s by omega]]
    field_simp [pos.ne',np.ne']
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun n : ℕ=>1-(j*n^(s-1):ℕ)*p n)
    (h:=fun _=>(1:ℝ)) (by simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub rare) tendsto_const_nhds
  · filter_upwards [valid] with n v
    simpa only [mul_neg,←sub_eq_add_neg] using one_add_mul_le_pow (show -2≤ -p n by change -2≤ -windowRate s r k c x n;linarith only [v.2]) (j*n^(s-1))
  · filter_upwards [valid] with n v
    exact pow_le_one₀ (sub_nonneg.mpr v.2) (sub_le_self _ v.1)

end DesignThresholds.Process
