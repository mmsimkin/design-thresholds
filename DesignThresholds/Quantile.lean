module

public import DesignThresholds.MainTheorem
public import DesignThresholds.BulkScale
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-! The boxed threshold of Theorem 1 as the first sampling probability
with a prescribed success probability. The median is the level 1/2. -/
noncomputable section
namespace DesignThresholds
open Filter Set
open scoped Topology Classical

def levelThreshold (success : ℝ→ℝ) (u : ℝ) : ℝ := sInf {p | p∈Icc (0:ℝ) 1 ∧ success p=u}

theorem Bernoulli.continuous_prob {E : Type*} [DecidableEq E] (Q : Finset E) (event : Finset E→Prop) :
    Continuous (fun p=>prob Q p event) := by
  unfold prob weight
  fun_prop

private theorem threshold_bracket {f : ℝ→ℝ} (cont : Continuous f) {lo hi u : ℝ}
    (a : 0≤lo) (b : lo≤hi) (c : hi≤1)
    (low : ∀p,0≤p → p≤lo → f p<u) (high : u≤f hi) :
    IsLeast {p | p∈Icc (0:ℝ) 1 ∧ f p=u} (levelThreshold f u) ∧ levelThreshold f u∈Icc lo hi := by
  let S := {p | p∈Icc (0:ℝ) 1 ∧ f p=u}
  have closed : IsClosed S := isClosed_Icc.inter (isClosed_eq cont continuous_const)
  obtain ⟨p,hp,eq⟩ := intermediate_value_Icc b cont.continuousOn ⟨(low lo a le_rfl).le,high⟩
  have pm : p∈S := ⟨⟨a.trans hp.1,hp.2.trans c⟩,eq⟩
  have least : IsLeast S (levelThreshold f u) := closed.isLeast_csInf ⟨p,pm⟩ ⟨0,fun _ w=>w.1.1⟩
  refine ⟨least,?_,(least.2 pm).trans hp.2⟩
  apply le_of_not_gt
  intro bad
  exact (low _ least.1.1.1 bad.le).ne least.1.2

private theorem level_limit (f : ℕ→ℝ→ℝ) (cont : ∀n,Continuous (f n)) (l : Filter ℕ) (below : l≤atTop)
    {s r : ℕ} (sp : 0<s) (rp : 0<r) {c u : ℝ} (cp : 0<c) (up : 0<u) (u1 : u<1)
    (sharp : ∀ ψ : ℝ,0<ψ → ψ<r → ∀ err : ℝ,0<err → ∀ᶠ n in l,SharpAt s r n c ψ err (f n)) :
    (∀ᶠ n in l,IsLeast {p | p∈Icc (0:ℝ) 1 ∧ f n p=u} (levelThreshold (f n) u)) ∧
      Tendsto (fun n=>levelThreshold (f n) u/rate s n c r) l (𝓝 1) := by
  have rr : 0<(r:ℝ) := Nat.cast_pos.mpr rp
  let err := min (u/2) ((1-u)/2)
  have ep : 0<err := lt_min (by positivity) (by linarith only [u1])
  have el : err<u := (min_le_left ..).trans_lt (by linarith only [up])
  have eu : u≤1-err := by linarith only [min_le_right (u/2) ((1-u)/2),u1]
  have step (ψ : ℝ) (pos : 0<ψ) (small : ψ<r) : ∀ᶠ n in l,
      IsLeast {p | p∈Icc (0:ℝ) 1 ∧ f n p=u} (levelThreshold (f n) u) ∧
        levelThreshold (f n) u∈Icc (rate s n c (r-ψ)) (rate s n c (r+ψ)) := by
    filter_upwards [sharp ψ pos small err ep,(Bulk.log_rate_small (c*(r+ψ)) zero_lt_one).filter_mono below,
      (eventually_ge_atTop (2:ℕ)).filter_mono below] with n ok valid hn
    have logp : 0<Real.log n := Real.log_pos (by exact_mod_cast (show 1<n by omega))
    have base : 0≤rate s n c (r-ψ) := by unfold rate;exact div_nonneg (mul_nonneg (mul_nonneg cp.le (sub_nonneg.mpr small.le)) logp.le) (by positivity)
    have cmp : rate s n c (r-ψ)≤rate s n c (r+ψ) := by unfold rate;gcongr;linarith only [pos]
    exact threshold_bracket (cont n) base cmp (valid s sp)
      (fun p nonneg lp=>((ok p nonneg (lp.trans (cmp.trans (valid s sp)))).1 lp).trans_lt el)
      (eu.trans ((ok _ (base.trans cmp) (valid s sp)).2 le_rfl))
  refine ⟨(step (r/2) (by positivity) (by linarith only [rr])).mono fun _ h=>h.1,?_⟩
  rw [Metric.tendsto_nhds]
  intro ε ep
  let ψ := min ((r:ℝ)/2) (ε*r/2)
  have ψp : 0<ψ := lt_min (by positivity) (by positivity)
  have ψs : ψ<r := (min_le_left ..).trans_lt (by linarith only [rr])
  have ψe : ψ<ε*r := (min_le_right ..).trans_lt (by nlinarith only [mul_pos ep rr])
  filter_upwards [step ψ ψp ψs,(eventually_ge_atTop (2:ℕ)).filter_mono below] with n h hn
  have ln : 0<Real.log n := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  let t := c*Real.log n/(n:ℝ)^s
  have tp : 0<t := by dsimp [t];positivity
  have form (x : ℝ) : rate s n c x=x*t := by dsimp [rate,t];ring
  have bounds := h.2
  simp only [Set.mem_Icc,form] at bounds
  rw [Real.dist_eq,abs_lt,form]
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ (mul_pos rr tp)]
    exact lt_of_lt_of_le (by nlinarith only [mul_pos (sub_pos.mpr ψe) tp]) bounds.1
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ (mul_pos rr tp)]
    exact lt_of_le_of_lt bounds.2 (by nlinarith only [mul_pos (sub_pos.mpr ψe) tp])

theorem ordinary_threshold_level {q r lam : ℕ} (hr : 1≤r) (rq : r<q) (lp : 1≤lam)
    {u : ℝ} (up : 0<u) (u1 : u<1) :
    let l := atTop ⊓ 𝓟 {n | Admissible q r lam n}
    let p (n : ℕ) := levelThreshold (ordinaryProb q r lam n) u
    (∀ᶠ n in l, IsLeast {t | t∈Icc (0:ℝ) 1 ∧ ordinaryProb q r lam n t=u} (p n)) ∧
      Tendsto (fun n=>p n/rate (q-r) n (q-r).factorial r) l (𝓝 1) := by
  apply level_limit _ (fun n=>Bernoulli.continuous_prob ..) _ inf_le_left (by omega) (by omega) (by positivity) up u1
  intro ψ pos small err ep
  obtain ⟨N,run⟩ := (main_theorem q r lam hr rq lp).1 ψ pos small err ep
  rw [eventually_inf_principal]
  exact (eventually_ge_atTop N).mono fun n hn=>run n hn

theorem partite_threshold_level {q r lam : ℕ} (hr : 1≤r) (rq : r<q) (lp : 1≤lam)
    {u : ℝ} (up : 0<u) (u1 : u<1) :
    let p (n : ℕ) := levelThreshold (partiteProb q r lam n) u
    (∀ᶠ n : ℕ in atTop,IsLeast {t | t∈Icc (0:ℝ) 1 ∧ partiteProb q r lam n t=u} (p n)) ∧
      Tendsto (fun n=>p n/rate (q-r) n 1 r) atTop (𝓝 1) := by
  apply level_limit _ (fun n=>Bernoulli.continuous_prob ..) _ le_rfl (by omega) (by omega) zero_lt_one up u1
  intro ψ pos small err ep
  exact eventually_atTop.mpr ((main_theorem q r lam hr rq lp).2 ψ pos small err ep)

end DesignThresholds
