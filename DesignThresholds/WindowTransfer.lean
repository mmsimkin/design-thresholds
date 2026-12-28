module

public import DesignThresholds.CriticalWindow
public import DesignThresholds.ArrivalMarginal
public import DesignThresholds.RankedPrefix

@[expose] public section

/-! A Bernoulli subset can be placed first in a uniform physical order.
Any fixed-p failure of the degree/solvability equivalence costs at most
the fraction of orders failing the hitting property. -/
noncomputable section
namespace DesignThresholds.Process
open Finset Bulk.Product Filter
open scoped Topology Classical
variable {V : Type} [DecidableEq V]

theorem degree_design_gap (Q F : Finset (Finset V)) (lam : ℕ) {p : ℝ} (pn : 0≤p) (p1 : p≤1) :
    Bernoulli.prob Q p (fun H=>∀e∈F,lam≤degree H e) - Bernoulli.prob Q p (Solvable F lam)
      ≤ 1-fraction Q F lam := by
  let deg (H : Finset (Finset V)) := ∀e∈F,lam≤degree H e
  let law : Law (fun _ : Q=>Bool) := ⟨fun _ o=>if o then p else 1-p,
    fun _ o=>by cases o <;> simp [pn,p1],fun _=>by rw [Fintype.sum_bool];simp⟩
  let hit (_ : Q) : Finset Bool := {true}
  let flag (x : Q→Bool) := (sampled hit x).map (Function.Embedding.subtype _)
  let w (o : Bool) := if o then p else 1-p
  let band (o : Bool) : ℕ := if o then 0 else 1
  let pay (π : ↥Q≃Fin Q.card) : ℝ := if Good Q F lam π then 1 else 0
  let ok (H : Finset (Finset V)) := ¬(deg H ∧ ¬Solvable F lam H)
  have transfer := physical_marginal Q law hit (p:=p) (by simp [hit,law]) ok
  have bound (π : ↥Q≃Fin Q.card) : prob law (fun x=>Good Q F lam (Arrival.order π band x))≤Bernoulli.prob Q p ok := by
    apply (prob_le_of_imp law _ _ ?_).trans_eq transfer
    intro x good bad
    have first := initial_of_ranked Q (Arrival.order π band x) (sampled hit x) (by
      intro i hi j hj
      have inA : x i=true := by simpa [hit,sampled] using hi
      have out : x j=false := by simpa [hit,sampled] using hj
      exact (Arrival.order_lt π band x i j).mpr (Or.inl (by simp [inA,out,band])))
    have card : (sampled hit x).card ≤ Q.card := (card_le_univ _).trans_eq (Fintype.card_coe Q)
    exact bad.2 ((first ▸ good (sampled hit x).card card) bad.1)
  have weights (π : ↥Q≃Fin Q.card) : ∑x : Q→Bool,(∏i,w (x i))*pay (Arrival.order π band x) =
      prob law (fun x=>Good Q F lam (Arrival.order π band x)) := by
    unfold prob;apply sum_congr rfl;intro x _
    by_cases g : Good Q F lam (Arrival.order π band x) <;> simp [pay,g,w,law]
  have sum := sum_le_sum (s:=univ) (fun π _=>(weights π).trans_le (bound π))
  rw [Arrival.uniform_order w (by rw [Fintype.sum_bool];simp [w]) band pay,sum_const,nsmul_eq_mul] at sum
  have count : (∑ π,pay π)=((univ.filter (Good Q F lam)).card:ℝ) := by simp [pay]
  rw [count] at sum
  have fp : fraction Q F lam ≤ Bernoulli.prob Q p ok := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr (orders_nonempty Q).card_pos)).mpr
    exact sum.trans_eq (mul_comm ..)
  have gap : Bernoulli.prob Q p ok = 1-(Bernoulli.prob Q p deg-Bernoulli.prob Q p (Solvable F lam)) := by
    rw [Bernoulli.prob_not,←Bernoulli.expect_indicator,←Bernoulli.expect_indicator Q p deg,
      ←Bernoulli.expect_indicator Q p (Solvable F lam),←Bernoulli.expect_sub]
    congr 1;apply Bernoulli.expect_congr;intro H _
    by_cases h : Solvable F lam H
    · have d : deg H := min_degree_of_solvable h
      simp [h,d]
    · by_cases d : deg H <;> simp [h,d]
  linarith only [fp,gap]

private theorem window_valid {s r : ℕ} (hs : 1≤s) (hr : 1≤r) (k : ℕ) (c x : ℝ) (cp : 0<c) :
    ∀ᶠ n : ℕ in atTop, 0≤windowRate s r k c x n ∧ windowRate s r k c x n ≤ 1 := by
  have scale := window_scale hr hs k 1 x 0 zero_lt_one (fun n=>n^s)
    (Eventually.of_forall fun _=>by simp) (Eventually.of_forall fun _=>by simp)
  have decay := scale.rate_zero.const_mul c
  simp only [mul_zero] at decay
  filter_upwards [scale.nonnegative,decay.eventually_le_const zero_lt_one] with n non small
  have eq : windowRate s r k c x n=c*windowRate s r k 1 x n := by dsimp [windowRate];ring
  rw [eq];exact ⟨mul_nonneg cp.le non,small⟩

private theorem gap_transfer {l : Filter ℕ} {P M : ℕ→ℝ} {v : ℝ} (limit : Tendsto M l (𝓝 v))
    (upper : ∀ᶠn in l,P n≤M n) (gap : ∀ε : ℝ,0<ε → ∀ᶠn in l,M n-P n≤ε) : Tendsto P l (𝓝 v) := by
  rw [Metric.tendsto_nhds] at limit ⊢
  intro ε ep
  filter_upwards [limit (ε/2) (by positivity),gap (ε/2) (by positivity),upper] with n near far ordered
  rw [Real.dist_eq,abs_lt] at near ⊢
  constructor <;> linarith only [near.1,near.2,far,ordered,ep]

/-- The ordinary solution window, along the admissible orders. -/
theorem ordinary_solution_window (hit : HittingTarget) {q r lam : ℕ} (hr : 1≤r) (rq : r<q) (lp : 1≤lam) (x : ℝ) :
    Tendsto (fun n=>ordinaryProb q r lam n (windowRate (q-r) r (lam-1) (q-r).factorial x n))
      (atTop ⊓ 𝓟 {n |Admissible q r lam n}) (𝓝 (Real.exp (-(1/(r.factorial:ℝ)* (r^(lam-1)/(lam-1).factorial)*Real.exp (-x))))) := by
  let P := windowRate (q-r) r (lam-1) (q-r).factorial x
  have valid := window_valid (s:=q-r) (by omega) hr (lam-1) (q-r).factorial x (by positivity)
  apply gap_transfer ((ordinary_degree_window hr rq lp x).mono_left inf_le_left)
  · apply Filter.Eventually.filter_mono inf_le_left
    filter_upwards [valid] with n pos
    exact Bernoulli.prob_mono_event pos.1 pos.2 (fun H _ h=>min_degree_of_solvable h)
  · intro ε ep
    obtain ⟨N,large⟩ := hit q r lam hr rq lp ε ep
    rw [eventually_inf_principal]
    filter_upwards [eventually_ge_atTop N,valid] with n hn pv
    intro adm
    have cmp := degree_design_gap (ordinary n q) (ordinary n r) lam pv.1 pv.2
    have bound := (large n hn).1 adm
    unfold ordinaryProb
    linarith only [cmp,bound]

theorem partite_solution_window (hit : HittingTarget) {q r lam : ℕ} (hr : 1≤r) (rq : r<q) (lp : 1≤lam) (x : ℝ) :
    Tendsto (fun n=>partiteProb q r lam n (windowRate (q-r) r (lam-1) 1 x n))
      atTop (𝓝 (Real.exp (-((q.choose r:ℝ)*(r^(lam-1)/(lam-1).factorial)*Real.exp (-x))))) := by
  have valid := window_valid (s:=q-r) (by omega) hr (lam-1) 1 x zero_lt_one
  apply gap_transfer (partite_degree_window hr rq lp x)
  · filter_upwards [valid] with n pos
    exact Bernoulli.prob_mono_event pos.1 pos.2 (fun H _ h=>min_degree_of_solvable h)
  · intro ε ep
    obtain ⟨N,large⟩ := hit q r lam hr rq lp ε ep
    filter_upwards [eventually_ge_atTop N,valid] with n hn pv
    have cmp := degree_design_gap (partite q n q) (partite q n r) lam pv.1 pv.2
    have bound := (large n hn).2
    unfold partiteProb
    linarith only [cmp,bound]

end DesignThresholds.Process
