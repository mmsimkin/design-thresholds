module

public import DesignThresholds.SharedResidual
public import DesignThresholds.Shared.UniformService

@[expose] public section

/-! Proposition 7. One sample supplies the residual and serves all adaptive requests. -/
noncomputable section
namespace DesignThresholds.Shared

universe uE uV

/-- The same residual and the same optional family support every state of the
adaptive request process. The retained completions use the given sample H. -/
structure ServingFamily {E V : Type*} [DecidableEq E] [DecidableEq V]
    (bd : E → Finset V) (host H : Finset E) (Z : Finset V) (d N : ℕ) (D ν C : ℝ) where
  tolerance : ℝ
  tolerance_pos : 0 < tolerance
  tolerance_le_one : tolerance ≤ 1
  residual : ResidualFamily bd host H Z d N D (ν/4) tolerance
  service : Pruning.AdaptiveService bd host H residual.K residual.family N D ν C

/-- Finite quantitative statement for a specified per-request constant and accuracy. -/
def ServiceLaw (d : ℕ) (C ν : ℝ) : Prop :=
  ∃ ω : ℝ, 0 < ω ∧ ∃ P₀ : ℝ, 0 < P₀ ∧ ∃ N₀ : ℕ,
    ∀ {E : Type uE} {V : Type uV} [DecidableEq E] [DecidableEq V] [Fintype V]
      (bd : E → Finset V) (host : Finset E) (vertices U Z : Finset V) (D p : ℝ) (c : ℕ),
      N₀ ≤ U.card → 0 < D → p ≤ 1 → P₀ ≤ p*D → Set.InjOn bd (host : Set E) →
      vertices.card ≤ d*U.card → U ⊆ vertices → (∀ e ∈ host, bd e ⊆ vertices) →
      (∀ e ∈ host, (bd e ∩ U).card = 1) → (∀ e ∈ host, (bd e).card = d) →
      (∀ x y, x ≠ y → (Greedy.through bd host x ∩ Greedy.through bd host y).card ≤ c) →
      c*Real.log U.card ≤ ω*D → (Z.card:ℝ) ≤ ω*U.card →
      (∀ v ∈ vertices, (1-ω)*D ≤ (Greedy.through bd host v).card ∧
        ((Greedy.through bd host v).card:ℝ) ≤ D) →
      Bernoulli.prob host p (fun H => ¬ Nonempty (ServingFamily bd host H Z d U.card D ν C)) ≤
        Real.exp (-((U.card:ℝ)^(1/3:ℝ)))

/-- The missing-support coefficient can be taken to be 4(log 8 + d)/3. -/
theorem serving_with_constant (d : ℕ) (hd : 0 < d) {ν : ℝ} (hν : 0 < ν) :
    ServiceLaw.{uE,uV} d (Pruning.serviceConstant d) ν := by
  obtain ⟨t,ht,ht',ω₁,hω₁,P₁,hP₁,N₁,random⟩ :=
    shared_residual.{uE,uV} d hd (show 0 < ν/4 by positivity)
  obtain ⟨τ,hτ,Nservice⟩ := Pruning.uniform_service.{uE,uV} d hd hν
  let ω := min ω₁ (τ / ((d.choose 2:ℝ)+1))
  have hω : 0 < ω := lt_min hω₁ (div_pos hτ (by positivity))
  obtain ⟨n,hn⟩ := exists_nat_ge (Real.exp 1)
  refine ⟨ω,hω,max 1 P₁,(by positivity),max n N₁,?_⟩
  intro E V _ _ _ bd host vertices U Z D p c big hD hp rate simple hverts slots inside one uniform
    codeg small forbidden degrees
  have Dge : 1 ≤ D := (le_max_left 1 P₁).trans (rate.trans (mul_le_of_le_one_left hD.le hp))
  have hp0 : 0 ≤ p := (pos_of_mul_pos_left ((lt_of_lt_of_le hP₁ (le_max_right 1 _)).trans_le rate) hD.le).le
  have logN : 1 ≤ Real.log U.card := by
    have eN := hn.trans (Nat.cast_le (α := ℝ).mpr ((le_max_left _ _).trans big))
    exact (Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le eN)).mpr eN
  have cap := slot_capacity bd host U one (fun v hv => (degrees v (slots hv)).2)
  have ratio := codegree_ratio hD logN (show ω ≤ τ/((d.choose 2:ℝ)+1) from min_le_right _ _) small
  have ωle : ω ≤ ω₁ := min_le_left _ _
  have prob := random bd host vertices U Z D p c ((le_max_right _ _).trans big) hD hp
    ((le_max_right _ _).trans rate) simple hverts slots inside one uniform codeg
    (small.trans (mul_le_mul_of_nonneg_right ωle hD.le))
    (forbidden.trans (mul_le_mul_of_nonneg_right ωle (Nat.cast_nonneg _)))
    (fun v hv => ⟨(mul_le_mul_of_nonneg_right (sub_le_sub_left ωle 1) hD.le).trans (degrees v hv).1,
      (degrees v hv).2⟩)
  apply le_trans _ prob
  apply Bernoulli.prob_mono_event hp0 hp
  intro H _ noService
  rintro ⟨family⟩
  apply noService
  refine ⟨⟨t,ht,ht',family,?_⟩⟩
  exact Nservice bd host H U family.K family.J family.family family.m U.card c D
    (by linarith only [Dge]) le_rfl ratio uniform one codeg family.live family.physical
    cap family.geometry family.activate (by linarith only [family.large]) family.entropy

/-- Proposition 7, with one rank-dependent constant chosen before the accuracy
and the physical host. Its exceptional probability is at most exp(−N^(1/3)). -/
theorem serving (d : ℕ) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ ν : ℝ, 0 < ν → ServiceLaw.{uE,uV} d C ν :=
  ⟨Pruning.serviceConstant d, Pruning.serviceConstant_pos d, fun _ hν => serving_with_constant d hd hν⟩

end DesignThresholds.Shared
