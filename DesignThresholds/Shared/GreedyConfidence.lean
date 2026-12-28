module

public import DesignThresholds.Shared.GreedyLossTail
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! Positive mass of greedy histories with small centered losses under c log N ≪ D. -/
noncomputable section
namespace DesignThresholds.Shared.Greedy

variable {S E V : Type*} [DecidableEq E] [DecidableEq V]

/-- Simultaneous strict deviation bounds along all prefixes of a single history. -/
def goodLoss (bd : E → Finset V) (next : S → Finset E → E → S) (running : S → Finset E → Bool)
    (vertices : Finset V) (s : S) (host : Finset E) (u : ℕ) (threshold : ℝ) (l : List E) : Prop :=
  ∀ v ∈ vertices, ∀ j ≤ u, |trackedSum bd next running v s host (l.take j)| < threshold

private theorem prob_complement (bd : E → Finset V) (host : Finset E) (u : ℕ) (good : List E → Prop) :
    historyProb bd host u (fun l => ¬ good l) + historyProb bd host u good = 1 := by
  classical
  unfold historyProb
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  rw [← sum_historyWeight bd host u]
  exact Finset.sum_congr rfl (fun l _ => by by_cases h : good l <;> simp [h])

private theorem prefactor {N d n u : ℕ} (hN : max 2 (8*d) ≤ N) (hn : n ≤ d*N) (hu : u ≤ N) :
    2 * (n:ℝ) * (u+1:ℝ) * Real.exp (-5*Real.log N) ≤ 1/2 := by
  have N2 : (2:ℝ) ≤ N := by exact_mod_cast (le_max_left _ _).trans hN
  have N8 : 8*(d:ℝ) ≤ N := by exact_mod_cast (le_max_right _ _).trans hN
  have hs : (n:ℝ) ≤ d*N := by exact_mod_cast hn
  have us : (u:ℝ)+1 ≤ 2*N := by linarith only [show (u:ℝ) ≤ N by exact_mod_cast hu, N2]
  have pos : 0 < (N:ℝ) := by linarith
  have exp_eq : Real.exp (-5*Real.log N) = ((N:ℝ)^5)⁻¹ := by
    rw [neg_mul, Real.exp_neg]
    exact congrArg Inv.inv (by simpa [Real.exp_log pos] using Real.exp_natCast_mul 5 (Real.log N))
  rw [exp_eq, ← div_eq_mul_inv, div_le_iff₀ (pow_pos pos _)]
  have count := mul_le_mul hs us (by positivity : 0 ≤ (u:ℝ)+1) (by positivity : 0 ≤ (d:ℝ)*N)
  have cube := pow_le_pow_right₀ (show 1 ≤ (N:ℝ) by linarith) (by decide : 3 ≤ 5)
  linarith only [count, mul_le_mul_of_nonneg_right N8 (sq_nonneg (N:ℝ)), cube]

/-- Choose the codegree tolerance before the host. For every N above the fixed
threshold, at least one half of the actual stopped history mass satisfies all
vertex/prefix inequalities. Codegree zero is included. -/
theorem good_loss_mass_uniform (d : ℕ) (hd : 0 < d) {δ K : ℝ} (hδ : 0 < δ) (hK : 0 < K) :
    ∃ ω : ℝ, 0 < ω ∧ ∃ N₀ : ℕ, ∀ {S E V : Type*} [DecidableEq E] [DecidableEq V],
    ∀ N ≥ N₀, ∀ (D : ℝ) (c u : ℕ), 0 < D → u ≤ N →
      c * Real.log N ≤ ω * D → ∀ (bd : E → Finset V) (host : Finset E) (vertices : Finset V),
      vertices.card ≤ d*N → (∀ e ∈ host, (bd e).card = d) →
      (∀ x y, x ≠ y → (through bd host x ∩ through bd host y).card ≤ c) →
      ∀ (next : S → Finset E → E → S) (running : S → Finset E → Bool) (Inv : S → Finset E → Prop),
      (∀ s H, Inv s H → ∀ e ∈ H, Inv (next s H e) (afterPick bd H e)) →
      (∀ v ∈ vertices, ∀ s H, Inv s H → H ⊆ host → running s H = true → meanLoss bd H v ≤ K*D/N) →
      ∀ s, Inv s host →
      historyProb bd host u (fun l => ¬ goodLoss bd next running vertices s host u (δ*D) l) ≤ 1/2 ∧
      1/2 ≤ historyProb bd host u (goodLoss bd next running vertices s host u (δ*D)) := by
  classical
  let b := min 1 (δ/(6*K))
  let ω := δ / (6*d) * b
  have dr : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have bp : 0 < b := lt_min (by norm_num) (div_pos hδ (by positivity))
  have wp : 0 < ω := mul_pos (div_pos hδ (by positivity)) bp
  refine ⟨ω, wp, max 2 (8*d), ?_⟩
  intro S E V _ _ N large D c u hD hu small bd host vertices hvertices uniform codeg next running Inv preserve mean s initial
  have N2 : (2:ℝ) ≤ N := by exact_mod_cast (le_max_left _ _).trans large
  have Npos : 0 < (N:ℝ) := by linarith
  have logpos := Real.log_pos (show 1 < (N:ℝ) by linarith)
  let t := 6*Real.log N/(δ*D)
  let M := K*D/N
  have tp : 0 < t := div_pos (mul_pos (by norm_num) logpos) (mul_pos hδ hD)
  have Mp : 0 < M := div_pos (mul_pos hK hD) Npos
  have tilt : t*(δ*D) = 6*Real.log N := div_mul_cancel₀ _ (mul_pos hδ hD).ne'
  have cap : t*(d*c:ℕ) ≤ b := by
    rw [Nat.cast_mul]
    dsimp [t]
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hδ hD)]
    have bound := mul_le_mul_of_nonneg_left small (show 0 ≤ 6*(d:ℝ) by positivity)
    have scale : (6*(d:ℝ))*ω = δ*b := by dsimp [ω]; field_simp
    linarith only [bound, congrArg (fun x => x*D) scale]
  have jump : |t| * (d*c:ℕ) ≤ 1 := (abs_of_pos tp).symm ▸ cap.trans (min_le_left _ _)
  have budget : (u:ℝ)*t^2*((d*c:ℕ)*M) ≤ Real.log N := by
    have totalM : (u:ℝ)*M ≤ K*D := by
      rw [← div_mul_cancel₀ (K*D) Npos.ne']
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) Mp.le).trans_eq (mul_comm _ _)
    have rate := (le_div_iff₀ (show 0 < 6*K by positivity)).mp (cap.trans (min_le_right _ _))
    have prod := mul_le_mul_of_nonneg_right rate (show 0 ≤ t*D by positivity)
    have main := mul_le_mul_of_nonneg_right totalM (show 0 ≤ t^2*(d*c:ℕ) by positivity)
    linarith only [prod, main, tilt]
  have tail := simultaneous_loss_tail bd next running Inv preserve Mp.le jump uniform codeg vertices
    mean initial u (t*(δ*D))
  have result : historyProb bd host u (fun l => ¬ goodLoss bd next running vertices s host u (δ*D) l) ≤ 1/2 := by
    have eq : (fun l => ¬ goodLoss bd next running vertices s host u (δ*D) l) =
        (fun l => ∃ v ∈ vertices, ∃ j ∈ Finset.range (u+1),
          t*(δ*D) ≤ |t*trackedSum bd next running v s host (l.take j)|) := by
      funext l
      simp [goodLoss, not_forall, abs_mul, abs_of_pos tp, tp]
    rw [eq]
    apply tail.trans
    apply le_trans _ (prefactor large hvertices hu)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.exp_le_exp.mpr (by linarith only [budget, tilt])
  exact ⟨result, by linarith only [result, prob_complement bd host u (goodLoss bd next running vertices s host u (δ*D))]⟩

/-- Specialization at fixed state, edge and vertex types. -/
theorem good_loss_mass (d : ℕ) (hd : 0 < d) {δ K : ℝ} (hδ : 0 < δ) (hK : 0 < K) :
    ∃ ω : ℝ, 0 < ω ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (D : ℝ) (c u : ℕ), 0 < D → u ≤ N →
      c * Real.log N ≤ ω * D → ∀ (bd : E → Finset V) (host : Finset E) (vertices : Finset V),
      vertices.card ≤ d*N → (∀ e ∈ host, (bd e).card = d) →
      (∀ x y, x ≠ y → (through bd host x ∩ through bd host y).card ≤ c) →
      ∀ (next : S → Finset E → E → S) (running : S → Finset E → Bool) (Inv : S → Finset E → Prop),
      (∀ s H, Inv s H → ∀ e ∈ H, Inv (next s H e) (afterPick bd H e)) →
      (∀ v ∈ vertices, ∀ s H, Inv s H → H ⊆ host → running s H = true → meanLoss bd H v ≤ K*D/N) →
      ∀ s, Inv s host →
      historyProb bd host u (fun l => ¬ goodLoss bd next running vertices s host u (δ*D) l) ≤ 1/2 ∧
      1/2 ≤ historyProb bd host u (goodLoss bd next running vertices s host u (δ*D)) := by
  obtain ⟨ω,hω,N₀,h⟩ := good_loss_mass_uniform d hd hδ hK
  exact ⟨ω,hω,N₀,@h S E V _ _⟩

end DesignThresholds.Shared.Greedy
