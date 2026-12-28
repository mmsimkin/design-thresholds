module

public import DesignThresholds.Shared.RandomResidual
public import DesignThresholds.Shared.SlotCount
public import DesignThresholds.Shared.Pruning
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-! Entropy consequences of the random restriction selection in Lemma 6.
A free positive parameter bounds both binomial losses uniformly, including at k=0. -/
namespace DesignThresholds.Shared.Restriction.Input

variable {E I V : Type*} [DecidableEq E] [DecidableEq I] [DecidableEq V]
variable {F : Input E I} {bd : E → Finset V} {J : Finset V} {d : ℕ} {Λ z : ℝ} {H : Finset E}

theorem Selection.count_upper (s : Selection F bd J d Λ z H) (D : ℕ)
    (cap : ∀ i ∈ F.slots, (F.pool i).card ≤ D) :
    s.packings.card ≤ D^(F.slots.card-s.L.card) := by
  let U := F.original.biUnion id
  have hd := fixed_slots_count s.packings U F.slot (F.slots \ s.L) (by
    intro P hp
    obtain ⟨M,hM,hsub⟩ := s.original_word P hp
    exact (Finset.subset_union_right.trans hsub).trans (Finset.subset_biUnion_of_mem id hM)) (by
    intro P hp
    obtain ⟨M,hM,hsub⟩ := s.original_word P hp
    have hslots : P.image F.slot ⊆ F.slots := F.occupied M hM ▸
      Finset.image_mono F.slot (Finset.subset_union_right.trans hsub)
    rw [← (s.geometry P hp).1, Finset.sdiff_sdiff_eq_self hslots]) (by
    intro P hp
    obtain ⟨M,hM,hsub⟩ := s.original_word P hp
    exact (F.unique M hM).mono (Finset.subset_union_right.trans hsub))
  calc
    _ ≤ _ := hd
    _ ≤ ∏ _i ∈ F.slots \ s.L, D := Finset.prod_le_prod fun i hi => cap i (Finset.mem_sdiff.mp hi).1
    _ = _ := by simp [Finset.card_sdiff_of_subset s.locations]

/-- Binomial entropy bound with any positive tilt, including a zero-size choice. -/
theorem log_choose_le (n k : ℕ) (hk : k ≤ n) {η : ℝ} (hη : 0 < η) :
    Real.log (n.choose k) ≤ n*Real.log (1+η) - k*Real.log η := by
  have h : η^k * (n.choose k : ℝ) ≤ (1+η)^n := by
    rw [add_comm (1:ℝ) η, add_pow]
    simpa only [one_pow, mul_one] using
      (Finset.single_le_sum (s := Finset.range (n+1))
        (f := fun j => η^j * (1:ℝ)^(n-j) * (n.choose j : ℝ)) (fun j _ => by positivity)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  have hc : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hl := Real.log_le_log (mul_pos (pow_pos hη _) hc) h
  rw [Real.log_mul (pow_pos hη _).ne' hc.ne', Real.log_pow, Real.log_pow] at hl
  linarith

/-- Equation (extract) with explicit finite losses. The original size lower bound is
expressed at the available mass z, after the random restriction and before pigeonholing. -/
theorem Selection.entropy_lower (s : Selection F bd J d Λ z H) {D η cost : ℝ}
    (hΛ : 0 < Λ) (hz : 0 < z) (hη : 0 < η) (hη' : η ≤ 1)
    (initial : F.slots.card * Real.log D - cost ≤ Real.log z) :
    ((F.slots.card - s.L.card : ℕ):ℝ) * Real.log D - cost - Real.log (F.slots.card+1 : ℕ) -
      (F.slots.card + (J.card:ℝ))*Real.log (1+η) +
      s.L.card*(Real.log D - Real.log Λ + (1+d)*Real.log η) ≤ Real.log s.packings.card := by
  have hL := Finset.card_le_card s.locations
  have hK := Finset.card_le_card s.residual
  have hcm : 0 < (F.slots.card.choose s.L.card : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hL)
  have hcj : 0 < (J.card.choose s.K.card : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hK)
  have hpack : 0 < (s.packings.card : ℝ) := Nat.cast_pos.mpr s.live.card_pos
  have hp := pow_pos hΛ s.L.card
  have hmlog := Real.log_le_log hz s.mass
  have hn : 0 < ((F.slots.card+1 : ℕ):ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  rw [Real.log_mul hn.ne' (by positivity), Real.log_mul hcm.ne' (by positivity),
    Real.log_mul (mul_pos hpack hcj).ne' hp.ne', Real.log_mul hpack.ne' hcj.ne', Real.log_pow] at hmlog
  have hk' : s.K.card ≤ s.L.card*d := s.size.trans_le (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have hk : (s.K.card:ℝ) ≤ s.L.card*(d:ℝ) := by exact_mod_cast hk'
  have hlog := Real.log_nonpos hη.le hη'
  rw [Nat.cast_sub hL]
  nlinarith only [hmlog, initial, log_choose_le _ _ hL hη, log_choose_le _ _ hK hη,
    mul_le_mul_of_nonpos_right hk hlog]

/-- The number of nonoptional positions times their net entropy gain is charged
to the finite errors. The gain grows as D/Λ grows for each fixed η. -/
theorem Selection.nonoptional_cost (s : Selection F bd J d Λ z H) (D : ℕ) (hD : 0 < D)
    (cap : ∀ i ∈ F.slots, (F.pool i).card ≤ D) {η cost : ℝ}
    (hΛ : 0 < Λ) (hz : 0 < z) (hη : 0 < η) (hη' : η ≤ 1)
    (initial : F.slots.card * Real.log D - cost ≤ Real.log z) :
    s.L.card*(Real.log D - Real.log Λ + (1+d)*Real.log η) ≤ cost + Real.log (F.slots.card+1 : ℕ)
      + (F.slots.card + (J.card:ℝ))*Real.log (1+η) := by
  have hc := s.count_upper D cap
  have hpos : 0 < (D:ℝ) := Nat.cast_pos.mpr hD
  have hmax : Real.log s.packings.card ≤ (F.slots.card-s.L.card : ℕ)*Real.log D := by
    rw [← Real.log_pow]
    exact Real.log_le_log (Nat.cast_pos.mpr s.live.card_pos) (by exact_mod_cast hc)
  linarith only [hmax, s.entropy_lower hΛ hz hη hη' initial]

/-- CONDITIONAL support comparison for every nonempty subfamily of a selection.
The only entropy inputs are the initial mass lower bound and the fixed-cover
entropy inequality with its uniform finite error. -/
theorem Selection.missing_support (s : Selection F bd J d Λ z H)
    (host : Finset E) (B : Finset (Finset E)) (hne : B.Nonempty) (hB : B ⊆ s.packings)
    (original : ∀ M ∈ F.original, M ⊆ host) {D N a cost upperError η : ℝ}
    (hD : 0 < D) (ha : 0 ≤ a) (capacity : (host.card : ℝ) ≤ N*D)
    (hΛ : 0 < Λ) (hz : 0 < z) (hη : 0 < η) (hη' : η ≤ 1)
    (initial : F.slots.card*Real.log D - cost ≤ Real.log z)
    (entropy : Pruning.FixedCoverEntropy bd host D d a upperError) :
    let r₀ : ℝ := (F.slots.card-s.L.card : ℕ)
    a*(((host \ Pruning.support B).card : ℝ)/D - (N-r₀)) ≤
      cost + Real.log (F.slots.card+1 : ℕ) + (F.slots.card+(J.card:ℝ))*Real.log (1+η)
      - s.L.card*(Real.log D - Real.log Λ + (1+d)*Real.log η) - r₀*(d-1)
      + (Real.log s.packings.card - Real.log B.card) + upperError := by
  have hhost : Pruning.support B ⊆ host := by
    intro e he
    obtain ⟨P,hp,heP⟩ := Finset.mem_biUnion.mp he
    obtain ⟨M,hm,hsub⟩ := s.original_word P (hB hp)
    exact original M hm (hsub (Finset.mem_union_right _ heP))
  have hUpper := entropy B (F.slots.card-s.L.card) (J \ (s.K ∪ covered bd s.Q)) hne hhost (by
    intro P hp
    obtain ⟨_, hsz, hm, _, _, hc, _⟩ := s.geometry P (hB hp)
    exact ⟨hm, by omega, hc⟩)
  have hLower := s.entropy_lower hΛ hz hη hη' initial
  have hcount : ((host \ Pruning.support B).card : ℝ) + (Pruning.support B).card = host.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hhost
  let r₀ : ℝ := (F.slots.card-s.L.card : ℕ)
  have hdef : ((host \ Pruning.support B).card : ℝ)/D - (N-r₀) ≤ (r₀*D - (Pruning.support B).card)/D := by
    rw [le_div_iff₀ hD, sub_mul, div_mul_cancel₀ _ hD.ne', sub_mul]
    linarith only [hcount, capacity]
  rw [mul_div_assoc] at hUpper
  dsimp only
  change Real.log B.card ≤ r₀*(Real.log D-d+1) - a*((r₀*D-(Pruning.support B).card)/D)+upperError at hUpper
  change r₀*Real.log D - _ - _ - _ + _ ≤ _ at hLower
  change a*(_ - (N-r₀)) ≤ _ - r₀*((d:ℝ)-1) + _ + _
  linarith only [hLower, hUpper, mul_le_mul_of_nonneg_left hdef ha]

end DesignThresholds.Shared.Restriction.Input
