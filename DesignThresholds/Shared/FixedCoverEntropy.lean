module

public import DesignThresholds.Shared.EntropyScalar
public import DesignThresholds.Shared.EntropyGrid
public import DesignThresholds.Shared.Pruning

@[expose] public section

/-! The uniform fixed-coverage entropy estimate from §5, in the form consumed by
Proposition 7. The error tolerance is chosen before the host and the packing family. -/
noncomputable section
namespace DesignThresholds.Shared.Entropy

variable {E V : Type*} [DecidableEq E] [DecidableEq V] [Fintype V]

/-- For every tolerance ε>0, requiring choose(d,2)c/D sufficiently small implies
the fixed-cover entropy inequality uniformly for every matching family in the
host. The linear missing-support coefficient is one. -/
theorem uniform_fixed_cover_entropy (d : ℕ) (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ {E V : Type*} [DecidableEq E] [DecidableEq V] [Fintype V]
      (host : Finset E) (bd : E → Finset V) (U : Finset V)
      (N c : ℕ) (D : ℝ), U.card ≤ N → 0 < D → (d.choose 2 : ℝ) * c / D ≤ τ →
      (∀ e ∈ host, (bd e).card = d) → (∀ e ∈ host, (bd e ∩ U).card = 1) →
      (∀ v w, v ≠ w → (Greedy.through bd host v ∩ Greedy.through bd host w).card ≤ c) →
      Pruning.FixedCoverEntropy bd host D d 1 (ε*N) := by
  classical
  obtain ⟨L, hL, τ, hτ, grid_error⟩ := choose_grid (d-1) hε
  refine ⟨τ, hτ, ?_⟩
  intro E V _ _ _ host bd U N c D uN hD small uniform one codeg F s J live host_sub pack
  obtain ⟨P₀, hP₀⟩ := live
  by_cases zero : s = 0
  · subst s
    have empty (P : Finset E) (hp : P ∈ F) : P = ∅ := Finset.card_eq_zero.mp (pack P hp).2.1
    have singleton : F = {∅} := by
      ext P
      exact ⟨fun h => Finset.mem_singleton.mpr (empty P h),
        fun h => (Finset.mem_singleton.mp h).symm ▸ (empty P₀ hP₀ ▸ hP₀)⟩
    simp [singleton, Pruning.support, mul_nonneg hε.le (Nat.cast_nonneg N)]
  let S := F.biUnion id
  have sub (P : Finset E) (hp : P ∈ F) : P ⊆ S := fun _ he => Finset.mem_biUnion.mpr ⟨P, hp, he⟩
  have s_pos := Nat.pos_of_ne_zero zero
  have P_pos : P₀.Nonempty := Finset.card_pos.mp ((pack P₀ hP₀).2.1.symm ▸ s_pos)
  obtain ⟨e₀, he₀⟩ := P_pos
  have eHost := host_sub (sub P₀ hP₀ he₀)
  have hdn : d ≤ Fintype.card V := (uniform e₀ eHost).symm ▸ Finset.card_le_univ (bd e₀)
  have unique_vertex (e : E) (he : e ∈ host) := Finset.card_eq_one.mp (one e he)
  let slot (e : E) := if he : e ∈ host then (unique_vertex e he).choose else (unique_vertex e₀ eHost).choose
  have single (e : E) (he : e ∈ host) : bd e ∩ U = {slot e} := by
    simpa [slot, he] using (unique_vertex e he).choose_spec
  have belongs (e : E) (he : e ∈ S) : slot e ∈ bd e ∧ slot e ∈ U := by
    apply Finset.mem_inter.mp
    rw [single e (host_sub he)]
    exact Finset.mem_singleton_self _
  have one_slot (e : E) (he : e ∈ S) (t : E) (ht : t ∈ S) (hv : slot e ∈ bd t) : slot t = slot e := by
    have hm := Finset.mem_inter.mpr ⟨hv, (belongs e he).2⟩
    rw [single t (host_sub ht)] at hm
    exact (Finset.mem_singleton.mp hm).symm
  let slots := S.image slot
  have occ (P : Finset E) (hp : P ∈ F) : P.image slot = slots :=
    occupied_support F bd slot id J (fun M hm => (pack M hm).2.2) (fun e he => (belongs e he).1) one_slot hp
  have uniq : Set.InjOn slot (P₀ : Set E) := by
    intro e he t ht eq
    exact (pack P₀ hP₀).1 he ht (belongs _ (sub _ hP₀ he)).1 (eq ▸ (belongs _ (sub _ hP₀ ht)).1)
  have ssize : slots.card = s := by
    rw [← occ P₀ hP₀, Finset.card_image_of_injOn uniq, (pack P₀ hP₀).2.1]
  have sn : slots.Nonempty := Finset.card_pos.mp (ssize ▸ s_pos)
  have inU : slots ⊆ U := by
    intro i hi
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi
    exact (belongs e he).2
  have sN : s ≤ N := ssize ▸ (Finset.card_le_card inU).trans uN
  have cS (v w : V) (hne : v ≠ w) : (Greedy.through bd S v ∩ Greedy.through bd S w).card ≤ c := by
    apply (Finset.card_le_card _).trans (codeg v w hne)
    exact Finset.inter_subset_inter (Finset.filter_subset_filter _ host_sub) (Finset.filter_subset_filter _ host_sub)
  have grid := grid_bound hd hdn hL F ⟨P₀, hP₀⟩ bd slot id slots sn occ J
    (fun P hp => (pack P hp).1) (fun P hp => (pack P hp).2.2)
    (fun e he => uniform e (host_sub he)) (fun e he => (belongs e he).1) one_slot cS
  rw [ssize, mul_div_assoc] at grid
  have support_pos : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨e₀, sub _ hP₀ he₀⟩)
  have s0 : 0 < (s:ℝ) := Nat.cast_pos.mpr s_pos
  let θ := (d.choose 2:ℝ)*c
  have av := grid_log_cap hD (div_pos support_pos s0) (show 0 ≤ θ by dsimp [θ]; positivity) hL (d-1)
  have noise := grid_error (θ/D) small
  have per : (∑ j : Fin L, Real.log (S.card / (s:ℝ)*(((j.val:ℝ)+1)/L)^(d-1)+θ)) / L ≤
      Real.log D - (d-1:ℕ) - (1-(S.card/(s:ℝ))/D) + ε := by linarith only [av, noise]
  apply grid.trans
  apply (mul_le_mul_of_nonneg_left per s0.le).trans
  rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have cancel : (s:ℝ)*(1-(S.card/s)/D) = (s*D-S.card)/D := by field_simp
  have small_total := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr sN) hε.le
  change _ ≤ (s:ℝ)*(Real.log D-d+1) - 1*((s:ℝ)*D-S.card)/D + ε*N
  rw [one_mul, mul_add, mul_sub, cancel]
  linarith only [small_total, show (s:ℝ)*(Real.log D - (d-1:ℝ)) = s*(Real.log D-d+1) by ring]

/-- Fixed-type specialization of the uniform estimate. -/
theorem fixed_cover_entropy (d : ℕ) (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (host : Finset E) (bd : E → Finset V) (U : Finset V)
      (N c : ℕ) (D : ℝ), U.card ≤ N → 0 < D → (d.choose 2 : ℝ) * c / D ≤ τ →
      (∀ e ∈ host, (bd e).card = d) → (∀ e ∈ host, (bd e ∩ U).card = 1) →
      (∀ v w, v ≠ w → (Greedy.through bd host v ∩ Greedy.through bd host w).card ≤ c) →
      Pruning.FixedCoverEntropy bd host D d 1 (ε*N) := by
  obtain ⟨τ, hτ, uniform⟩ := uniform_fixed_cover_entropy d hd hε
  exact ⟨τ, hτ, uniform⟩

end DesignThresholds.Shared.Entropy
