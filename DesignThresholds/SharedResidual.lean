module

public import DesignThresholds.Shared.ResidualFamily
public import DesignThresholds.Shared.StartingFamily
public import DesignThresholds.Shared.RestrictionParameters

@[expose] public section

/-! The shared-residual theorem of §5 with finite uniform tolerances. -/
noncomputable section
namespace DesignThresholds.Shared

variable {E V : Type*} [DecidableEq E] [DecidableEq V]

/-- Convert the paper's codegree scale into the fixed-coverage error tolerance. -/
theorem codegree_ratio {N d c : ℕ} {D ω τ : ℝ} (hD : 0 < D)
    (hlog : 1 ≤ Real.log N) (hω : ω ≤ τ / ((d.choose 2:ℝ)+1))
    (small : c*Real.log N ≤ ω*D) : (d.choose 2:ℝ)*c/D ≤ τ := by
  let k : ℝ := d.choose 2
  have kp : 0 ≤ k := Nat.cast_nonneg _
  have hcap := (le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) c) hlog).trans small
  have h := (le_div_iff₀ (by positivity : 0 < k+1)).mp hω
  have hωD := mul_le_mul_of_nonneg_right h hD.le
  have pre := mul_le_mul_of_nonneg_right hcap (show 0 ≤ k+1 by positivity)
  rw [div_le_iff₀ hD]
  change k*c ≤ τ*D
  linarith only [pre,hωD,Nat.cast_nonneg (α := ℝ) c]

omit [DecidableEq E] in
/-- The one-slot axiom charges each physical edge exactly once. -/
theorem slot_capacity (bd : E → Finset V) (host : Finset E) (U : Finset V) {D : ℝ}
    (one : ∀ e ∈ host, (bd e ∩ U).card = 1)
    (degrees : ∀ v ∈ U, ((Greedy.through bd host v).card:ℝ) ≤ D) :
    (host.card:ℝ) ≤ U.card*D := by
  have eq := Greedy.card_eq_slot_sum bd host U (fun e he => by
    rw [show U.filter (· ∈ bd e) = bd e ∩ U by ext x; simp [and_comm],one e he])
  rw [eq,Nat.cast_sum]
  simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum degrees

universe uE uV

/-- Shared residuals for a Bernoulli sample of a simple, nearly regular,
uniform slot host (Lemma 6). For any tolerance η, the subfamily loss tolerance
t, the input error ω and both size thresholds are fixed before the host. -/
theorem shared_residual (d : ℕ) (hd : 0 < d) {η : ℝ} (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∃ ω : ℝ, 0 < ω ∧ ∃ P₀ : ℝ, 0 < P₀ ∧ ∃ N₀ : ℕ,
    ∀ {E : Type uE} {V : Type uV} [DecidableEq E] [DecidableEq V] [Fintype V]
      (bd : E → Finset V) (host : Finset E) (vertices U Z : Finset V) (D p : ℝ) (c : ℕ),
      N₀ ≤ U.card → 0 < D → p ≤ 1 → P₀ ≤ p*D → Set.InjOn bd (host : Set E) →
      vertices.card ≤ d*U.card → U ⊆ vertices → (∀ e ∈ host, bd e ⊆ vertices) →
      (∀ e ∈ host, (bd e ∩ U).card = 1) → (∀ e ∈ host, (bd e).card = d) →
      (∀ x y, x ≠ y → (Greedy.through bd host x ∩ Greedy.through bd host y).card ≤ c) →
      c*Real.log U.card ≤ ω*D → (Z.card:ℝ) ≤ ω*U.card →
      (∀ v ∈ vertices, (1-ω)*D ≤ (Greedy.through bd host v).card ∧
        ((Greedy.through bd host v).card:ℝ) ≤ D) →
      Bernoulli.prob host p (fun H => ¬ Nonempty (ResidualFamily bd host H Z d U.card D η t)) ≤
        Real.exp (-((U.card:ℝ)^(1/3:ℝ))) := by
  classical
  let B : ℝ := 2*((d-1:ℕ):ℝ)+1
  obtain ⟨t,ht,ht1,τ,hτ,h₀,hh₀,n₁,select⟩ :=
    Restriction.Input.initial_family_to_residual.{uE,uV,uV} d hd B hη
  obtain ⟨ω₁,hω₁,n₂,start⟩ := uniform_starting_family.{uE,uV} d hd ht
  obtain ⟨n₃,hn₃⟩ := exists_nat_ge (Real.exp 1)
  let ω := min (min ω₁ (1/2)) (τ/((d.choose 2:ℝ)+1))
  have ωpos : 0 < ω := lt_min (lt_min hω₁ (by norm_num)) (div_pos hτ (by positivity))
  have ωstart : ω ≤ ω₁ := (min_le_left _ _).trans (min_le_left _ _)
  have ωhalf : ω ≤ 1/2 := (min_le_left _ _).trans (min_le_right _ _)
  let P₀ := (max 2 h₀)^16
  have Ppos : 0 < P₀ := pow_pos (lt_of_lt_of_le (by norm_num) (le_max_left 2 h₀)) _
  refine ⟨t,ht,ht1,ω,ωpos,P₀,Ppos,max (max n₁ n₂) (max n₃ (max 2 d)),?_⟩
  intro E V _ _ _ bd host vertices U Z D p c large hD hp' hprod simple size slots inside one uniform codeg small forbidden degrees
  have n1 := ((le_max_left n₁ n₂).trans (le_max_left _ _)).trans large
  have n2 := ((le_max_right n₁ n₂).trans (le_max_left _ _)).trans large
  have n3 := ((le_max_left n₃ (max 2 d)).trans (le_max_right _ _)).trans large
  have Nbig := ((le_max_right n₃ (max 2 d)).trans (le_max_right _ _)).trans large
  have N2 := (le_max_left 2 d).trans Nbig
  have dN := (le_max_right 2 d).trans Nbig
  have Np : 0 < U.card := by omega
  have logN : 1 ≤ Real.log U.card := (Real.le_log_iff_exp_le (Nat.cast_pos (α := ℝ).mpr Np)).mpr
    (hn₃.trans (Nat.cast_le.mpr n3))
  have ωD := mul_le_mul_of_nonneg_right ωstart hD.le
  obtain ⟨F⟩ := start bd host vertices U Z D c n2 hD size slots inside one uniform codeg
    (small.trans ωD) (forbidden.trans (mul_le_mul_of_nonneg_right ωstart (Nat.cast_nonneg _))) (by
      intro v hv
      obtain ⟨hlo,hhi⟩ := degrees v hv
      exact ⟨by linarith only [ωD,hlo],hhi⟩)
  obtain ⟨v,hv⟩ := Finset.card_pos.mp Np
  have witness : D/2 ≤ (Greedy.through bd host v).card := by
    have low := (degrees v (slots hv)).1
    linarith only [low,mul_le_mul_of_nonneg_right ωhalf hD.le]
  obtain ⟨b,hp,hdeg,_,_,scale,hh,hlog⟩ :=
    Restriction.Input.rates_of_simple_host bd simple inside uniform size witness N2 dN hD hp' hprod
  have cap (i : V) : ((F.input.pool i).card:ℝ) ≤ b.degree := by
    rw [hdeg]
    by_cases hi : i ∈ F.input.slots
    · exact F.capacity i hi
    · have pool_empty : F.input.pool i = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨hpool, rfl⟩ := Finset.mem_filter.mp he
        obtain ⟨M, hM, hmem⟩ := Finset.mem_biUnion.mp hpool
        exact hi (F.input.occupied M hM ▸ Finset.mem_image_of_mem F.input.slot hmem)
      simpa only [pool_empty,Finset.card_empty,Nat.cast_zero] using hD.le
  have capacity := slot_capacity bd host U one (fun w hw => (degrees w (slots hw)).2)
  have ratio := codegree_ratio (d := d) hD logN (show ω ≤ τ/((d.choose 2:ℝ)+1) from min_le_right _ _) small
  have tail := select F.input b bd F.J U host U.card c n1 hh hlog scale (Finset.card_le_card F.slots)
    F.large ((Finset.card_le_card F.inside).trans size) (fun M hM => ⟨F.host_edges M hM,F.pack M hM⟩)
    cap (hdeg ▸ capacity) le_rfl (hdeg ▸ ratio) uniform one codeg (hdeg ▸ F.entropy)
  rw [← hdeg,← hp]
  apply (Bernoulli.prob_mono_event b.hp.le b.hp' ?_).trans tail
  intro H _ hbad hsel
  obtain ⟨s,bounds⟩ := hsel
  exact hbad ⟨ResidualFamily.of_selection s bounds F.avoid F.host_edges⟩

end DesignThresholds.Shared
