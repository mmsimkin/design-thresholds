module

public import DesignThresholds.Shared.FixedCoverEntropy

@[expose] public section

/-! The deterministic adaptive service conclusion of Proposition 7. -/
noncomputable section
namespace DesignThresholds.Shared.Pruning

variable {E V : Type*} [DecidableEq E] [DecidableEq V]

/-- Fixed cost per distinct request, independent of the initial tolerance. -/
def serviceConstant (d : ℕ) : ℝ := (Real.log 8 + d) / (3/4)

theorem serviceConstant_pos (d : ℕ) : 0 < serviceConstant d :=
  div_pos (add_pos_of_pos_of_nonneg (Real.log_pos (by norm_num)) (Nat.cast_nonneg _)) (by norm_num)

/-- A strategy for every adaptive request sequence. Q records all distinct requests,
including cancelled ones. A single member containing Q works for every active subset. -/
structure AdaptiveService (bd : E → Finset V) (host retained : Finset E) (K : Finset V)
    (A : Finset (Finset E)) (N : ℕ) (D ν C : ℝ) : Prop where
  initial_state : ∃ B, Service ((1/8)/D) A ∅ B
  advance : ∀ {Q B}, Service ((1/8)/D) A Q B → ∀ e ∈ support B,
    ∃ B' ⊆ B, Service ((1/8)/D) A (insert e Q) B'
  missing : ∀ {Q B}, Service ((1/8)/D) A Q B →
    ((host \ support B).card : ℝ) ≤ (ν*N+C*Q.card)*D
  witness : ∀ {Q B}, Service ((1/8)/D) A Q B →
    ∃ P ∈ B, Q ⊆ P ∧ ∀ S ⊆ Q, ∃ T ⊆ retained, Matching bd T ∧ covered bd T = K ∪ covered bd S

/-- After cancellations the common optional witness still avoids the residual and
the forbidden vertices. Every requested activation has a retained matching also
avoiding the forbidden vertices. -/
theorem AdaptiveService.avoiding_witness {bd : E → Finset V} {host retained : Finset E}
    {K Z : Finset V} {A B : Finset (Finset E)} {Q : Finset E} {N : ℕ} {D ν C : ℝ}
    (service : AdaptiveService bd host retained K A N D ν C)
    (state : Service ((1/8)/D) A Q B) (residual : Disjoint K Z)
    (avoid : ∀ P ∈ A, Disjoint (covered bd P) (K ∪ Z)) :
    ∃ P ∈ B, Q ⊆ P ∧ Disjoint (covered bd P) (K ∪ Z) ∧
      ∀ S ⊆ Q, ∃ T ⊆ retained, Matching bd T ∧ covered bd T = K ∪ covered bd S ∧
        Disjoint (covered bd T) Z := by
  obtain ⟨P, hp, pinned, activate⟩ := service.witness state
  have hP := avoid P (state.subfamily hp)
  refine ⟨P, hp, pinned, hP, ?_⟩
  intro S hS
  obtain ⟨T, hT, matchT, coverT⟩ := activate S hS
  refine ⟨T, hT, matchT, coverT, ?_⟩
  rw [coverT, Finset.disjoint_union_left]
  refine ⟨residual, (Finset.disjoint_union_right.mp hP).2.mono_left ?_⟩
  intro v hv
  obtain ⟨e, he, hev⟩ := (mem_covered bd).mp hv
  exact (mem_covered bd).mpr ⟨e, pinned (hS he), hev⟩

/-- Service from an actual starting family and the finite joint error budget.
All pins may exhaust a packing. No lower bound on the residual packing size is used. -/
theorem service_from_entropy (bd : E → Finset V) {host retained : Finset E} {K J : Finset V}
    {A : Finset (Finset E)} {m N d : ℕ} {D ν e₁ e₂ : ℝ} (hD : 1/4 ≤ D)
    (nonempty : A.Nonempty) (hosted : support A ⊆ host) (capacity : (host.card:ℝ) ≤ N*D)
    (pack : ∀ P ∈ A, Matching bd P ∧ P.card = m ∧ covered bd P = J)
    (activate : ∀ P ∈ A, Activates bd retained P K)
    (initial : m * (Real.log D - d + 1) - e₁ ≤ Real.log A.card)
    (entropy : FixedCoverEntropy bd host D d 1 e₂)
    (errors : (N:ℝ) - m + e₁ + e₂ ≤ (3/4)*(ν*N)) :
    AdaptiveService bd host retained K A N D ν (serviceConstant d) := by
  have pos : 0 < D := lt_of_lt_of_le (by norm_num) hD
  have ht : 0 < (1/8)/D := div_pos (by norm_num) pos
  have half : (1/8)/D ≤ 1/2 := (div_le_iff₀ pos).mpr (by linarith)
  refine ⟨start nonempty ht half, fun h _ he => request h ht half he, ?_,
    fun h => common_witness bd h activate⟩
  intro Q B h
  have bound := missing_support bd pos (by norm_num : (0:ℝ) < 1/8)
    (by norm_num : (0:ℝ) < 1 - 2*(1/8)) h hosted capacity pack initial entropy
    (budget := ν*N) (by linarith only [errors])
  apply (div_le_iff₀ pos).mp
  convert bound using 1
  norm_num [serviceConstant]

/-- The fixed-cover tolerance is chosen before the host. Starting entropy, uncovered
slots and the fixed-cover upper estimate each receive one quarter of the error budget. -/
theorem uniform_service (d : ℕ) (hd : 0 < d) {ν : ℝ} (hν : 0 < ν) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ {E V : Type*} [DecidableEq E] [DecidableEq V] [Fintype V]
      (bd : E → Finset V) (host retained : Finset E) (U K J : Finset V)
      (A : Finset (Finset E)) (m N c : ℕ) (D : ℝ),
      1/4 ≤ D → U.card ≤ N → (d.choose 2 : ℝ)*c/D ≤ τ →
      (∀ e ∈ host, (bd e).card = d) → (∀ e ∈ host, (bd e ∩ U).card = 1) →
      (∀ x y, x ≠ y → (Greedy.through bd host x ∩ Greedy.through bd host y).card ≤ c) →
      A.Nonempty → support A ⊆ host → (host.card:ℝ) ≤ N*D →
      (∀ P ∈ A, Matching bd P ∧ P.card = m ∧ covered bd P = J) →
      (∀ P ∈ A, Activates bd retained P K) →
      (N:ℝ) - m ≤ (ν/4)*N →
      m * (Real.log D - d + 1) - (ν/4)*N ≤ Real.log A.card →
      AdaptiveService bd host retained K A N D ν (serviceConstant d) := by
  obtain ⟨τ, hτ, upper⟩ := Entropy.uniform_fixed_cover_entropy d hd (div_pos hν (by norm_num : (0:ℝ) < 4))
  refine ⟨τ,hτ,?_⟩
  intro E V _ _ _ bd host retained U K J A m N c D hD hU small uniform one codeg
    nonempty hosted capacity pack activate size initial
  exact service_from_entropy bd hD nonempty hosted capacity pack activate initial
    (upper host bd U N c D hU (lt_of_lt_of_le (by norm_num) hD) small uniform one codeg)
    (by linarith only [size])

end DesignThresholds.Shared.Pruning
