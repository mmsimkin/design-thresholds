module

public import DesignThresholds.Shared.GreedyStop
public import DesignThresholds.Shared.GreedyBootstrap

@[expose] public section

/-! Degree tracking gives the branching counts used to enumerate greedy matchings. -/
namespace DesignThresholds.Shared.Greedy

variable {E V : Type*} [DecidableEq E] [DecidableEq V] (bd : E → Finset V)

/-- A sampled trajectory reaches its horizon or else stops on an empty host. -/
theorem horizon_of_mem {host : Finset E} {l : List E} {u : ℕ}
    (hl : l ∈ histories bd host u) :
    l.length ≤ u ∧ (l.length < u → remaining bd host l = ∅) := by
  induction u generalizing host l with
  | zero =>
    have eq : l = [] := by simpa [histories] using hl
    simp [eq]
  | succ u ih =>
    by_cases live : host.Nonempty
    · rw [histories, ite_eq_left live] at hl
      obtain ⟨e, _, hm⟩ := Finset.mem_biUnion.mp hl
      obtain ⟨l', hmem, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hle, hstop⟩ := ih hmem
      exact ⟨Nat.succ_le_succ hle, fun h => hstop (Nat.lt_of_succ_lt_succ h)⟩
    · have eq : l = [] := by simpa [histories, live] using hl
      simp [eq, remaining, Finset.not_nonempty_iff_eq_empty.mp live]

/-- At accuracy bD every living slot has degree at least a times its predicted
degree. Hence the history reaches u picks and has the indicated branching
factor at every earlier prefix. -/
theorem branch_of_tracking {host : Finset E} {vertices U : Finset V} {u k : ℕ} {l : List E}
    {a b D γ : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hD : 0 < D) (hγ : 0 < γ)
    (hu : (u:ℝ) ≤ (1-γ)*U.card) (hb : b ≤ (1-a)*γ^k)
    (slots : U ⊆ vertices) (oneSlot : ∀ f ∈ host, (U.filter (· ∈ bd f)).card = 1)
    (mem : l ∈ histories bd host u)
    (track : ∀ j ≤ l.length, degreeError bd host vertices U.card k D (l.take j) ≤ b*D) :
    l.length = u ∧ ∀ j < u,
      (a*D)*((U.card-j:ℕ):ℝ)*(((U.card-j:ℕ):ℝ)/U.card)^k ≤
        (remaining bd host (l.take j)).card := by
  have leg := legal_of_mem bd mem
  obtain ⟨hle, hstop⟩ := horizon_of_mem bd mem
  have jlt {j : ℕ} (hj : j < u) : j < U.card := by
    have ju : (j:ℝ) < u := Nat.cast_lt.mpr hj
    have cap := mul_nonneg hγ.le (Nat.cast_nonneg (α := ℝ) U.card)
    exact Nat.cast_lt.mp (by linarith only [ju,hu,cap] : (j:ℝ) < U.card)
  have branch (j : ℕ) (hj : j < u) (jlen : j ≤ l.length) :
      (a*D)*((U.card-j:ℕ):ℝ)*(((U.card-j:ℕ):ℝ)/U.card)^k ≤
        (remaining bd host (l.take j)).card := by
    have len : (l.take j).length = j := by simp [List.length_take, min_eq_left jlen]
    have curve := predicted_lower (Nat.zero_lt_of_lt (jlt hj)) hj.le hD.le hγ.le hu (k := k)
    have abserr : b*D ≤ (1-a)*predicted U.card k D j := calc
      _ ≤ ((1-a)*γ^k)*D := mul_le_mul_of_nonneg_right hb hD.le
      _ = (1-a)*(D*γ^k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left curve (sub_nonneg.mpr ha1)
    have live (v : V) (hv : v ∈ liveVertices bd U (l.take j)) :
        a*predicted U.card k D j ≤ (through bd (remaining bd host (l.take j)) v).card := by
      have hmem : v ∈ liveVertices bd vertices (l.take j) :=
        Finset.mem_sdiff.mpr ⟨slots (Finset.mem_sdiff.mp hv).1, (Finset.mem_sdiff.mp hv).2⟩
      have dif := (abs_le.mp ((le_degreeError bd hmem).trans (track j jlen))).1
      rw [len] at dif
      linarith only [dif, abserr]
    have count := remaining_card_lower bd (legal_take bd leg j) oneSlot live
    rw [len] at count
    apply le_trans _ count
    rw [Nat.cast_sub (jlt hj).le, predicted]
    exact le_of_eq (by ring)
  have full : l.length = u := by
    apply le_antisymm hle
    by_contra! short
    have estimate := branch l.length short le_rfl
    rw [List.take_length, hstop short, Finset.card_empty, Nat.cast_zero] at estimate
    have pos : 0 < ((U.card-l.length:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt (jlt short))
    have Np : 0 < (U.card:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (jlt short))
    exact (not_lt_of_ge estimate) (mul_pos (mul_pos (mul_pos ha hD) pos) (pow_pos (div_pos pos Np) k))
  exact ⟨full, fun j hj => branch j hj (full ▸ hj.le)⟩

end DesignThresholds.Shared.Greedy
