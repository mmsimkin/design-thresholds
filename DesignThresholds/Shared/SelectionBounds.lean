module

public import DesignThresholds.Shared.SelectionEntropy
public import DesignThresholds.Shared.FixedCoverEntropy

@[expose] public section

/-! Uniform tolerance estimates for the extracted common-residual family in §5. -/

noncomputable section
namespace DesignThresholds.Shared.Restriction.Input

variable {E I V : Type*} [DecidableEq E] [DecidableEq I] [DecidableEq V]
variable {F : Input E I} {bd : E → Finset V} {J : Finset V} {d : ℕ} {Λ z : ℝ} {H : Finset E}

/-- Quantitative conclusions for the same selection and all of its sufficiently large
subfamilies. The assignment witnesses are carried by the original `Selection.geometry`. -/
structure Selection.Bounds (s : Selection F bd J d Λ z H) (host : Finset E) (N : ℕ) (D η t : ℝ) : Prop where
  residual_small : (s.K.card : ℝ) ≤ η*N
  packing_large : ∀ P ∈ s.packings, (1-η)*N ≤ (P.card : ℝ)
  entropy : ((F.slots.card-s.L.card : ℕ) : ℝ) * (Real.log D - d + 1) - η*N ≤ Real.log s.packings.card
  support : ∀ B ⊆ s.packings, B.Nonempty → Real.log ((s.packings.card : ℝ)/B.card) ≤ t*N →
    ((host \ Pruning.support B).card : ℝ) ≤ η*N*D

private theorem selection_bounds (s : Selection F bd J d Λ z H) (host : Finset E) {N : ℕ} {D η t w : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1) (hη : (2*d+8)*t ≤ η) (hn : F.slots.card ≤ N)
    (hm : (1-t)*N ≤ (F.slots.card : ℝ)) (hJ : J.card ≤ d*N)
    (hD : 0 < D) (hΛ : 0 < Λ) (hz : 0 < z) (hw : 0 < w) (hw' : w ≤ 1)
    (original : ∀ M ∈ F.original, M ⊆ host) (cap : ∀ i ∈ F.slots, ((F.pool i).card : ℝ) ≤ D)
    (capacity : (host.card : ℝ) ≤ N*D) (logloss : Real.log (F.slots.card+1 : ℕ) ≤ t*N)
    (tiltloss : (1+d)*w ≤ t) (gain : (d+4)/t ≤ Real.log D - Real.log Λ + (1+d)*Real.log w)
    (initial : F.slots.card*Real.log D - (((d : ℝ)-1)+2*t)*N ≤ Real.log z)
    (upper : Pruning.FixedCoverEntropy bd host D d 1 (t*N)) : s.Bounds host N D η t := by
  let r₀ := F.slots.card - s.L.card
  let g := Real.log D - Real.log Λ + (1+d)*Real.log w
  have hsum : (r₀ : ℝ) + s.L.card = F.slots.card := by exact_mod_cast Nat.sub_add_cancel (Finset.card_le_card s.locations)
  have hpow := s.count_upper ⌊D⌋₊ (fun i hi => Nat.le_floor (cap i hi))
  have hlog : Real.log s.packings.card ≤ r₀*Real.log D := by
    rw [← Real.log_pow]
    apply Real.log_le_log (Nat.cast_pos.mpr s.live.card_pos)
    have hh : (s.packings.card : ℝ) ≤ (⌊D⌋₊ : ℝ)^r₀ := by exact_mod_cast hpow
    exact hh.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hD.le) _)
  have hmn : (F.slots.card : ℝ) ≤ N := Nat.cast_le.mpr hn
  have hJn : (J.card : ℝ) ≤ d*N := by exact_mod_cast hJ
  have tilt : (F.slots.card+(J.card : ℝ))*Real.log (1+w) ≤ t*N := by
    have hpos := Real.log_nonneg (show 1 ≤ 1+w by linarith)
    have h₁ : Real.log (1+w) ≤ w := by linarith only [Real.log_le_sub_one_of_pos (show 0 < 1+w by positivity)]
    have h₂ := mul_le_mul (add_le_add hmn hJn) h₁ hpos (show 0 ≤ (N : ℝ)+d*N by positivity)
    linarith only [h₂, mul_le_mul_of_nonneg_right tiltloss (Nat.cast_nonneg (α := ℝ) N)]
  have lo := s.entropy_lower hΛ hz hw hw' initial
  change (r₀ : ℝ)*Real.log D - _ - _ - _ + s.L.card*g ≤ _ at lo
  have hg : (d : ℝ)+4 ≤ t*g := by simpa [mul_comm] using (div_le_iff₀ ht).mp gain
  have hgp : 0 ≤ g := (div_nonneg (by positivity) ht.le).trans gain
  have hkg : 0 ≤ s.L.card*g := mul_nonneg (Nat.cast_nonneg _) hgp
  have hl : (s.L.card : ℝ) ≤ t*N := by
    have hs : s.L.card*g ≤ ((d : ℝ)+4)*N := by
      linarith only [lo, hlog, tilt, logloss, mul_le_mul_of_nonneg_right ht' (Nat.cast_nonneg (α := ℝ) N), Nat.cast_nonneg (α := ℝ) N]
    apply le_of_mul_le_mul_left (a := ((d : ℝ)+4)) _ (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (α := ℝ) s.L.card), mul_le_mul_of_nonneg_right hs ht.le]
  have diff : (N : ℝ)-r₀ ≤ 2*t*N := by linarith only [hm, hsum, hl]
  have delta := mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg (α := ℝ) N)
  have tN : 0 ≤ t*N := by positivity
  have dtn : 0 ≤ (d : ℝ)*(t*N) := by positivity
  have dloss := mul_le_mul_of_nonneg_left diff (Nat.cast_nonneg (α := ℝ) d)
  have rN : (r₀ : ℝ) ≤ N := by linarith only [hmn, hsum, Nat.cast_nonneg (α := ℝ) s.L.card]
  constructor
  · have hk : (s.K.card : ℝ) ≤ s.L.card*d := by
      exact_mod_cast s.size.trans_le (Nat.mul_le_mul_right d (Nat.sub_le _ _))
    linarith only [hk, mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) d), delta, dtn, tN]
  · intro P hP
    have size : (P.card : ℝ) = r₀ := by exact_mod_cast (by have := (s.geometry P hP).2.1; dsimp [r₀]; omega : P.card = r₀)
    rw [size]
    linarith only [diff, delta, dtn, tN]
  · change (r₀ : ℝ)*_ - _ ≤ _
    linarith only [lo, logloss, tilt, hkg, dloss, delta, tN, dtn, rN]
  · intro B sub live close
    rw [Real.log_div (Nat.cast_pos.mpr s.live.card_pos).ne' (Nat.cast_pos.mpr live.card_pos).ne'] at close
    have h := s.missing_support host B live sub original hD zero_le_one capacity hΛ hz hw hw' initial upper
    change 1*(_ - ((N : ℝ)-r₀)) ≤ _ + _ + _ - s.L.card*g - r₀*(d-1) + _ + t*N at h
    apply (div_le_iff₀ hD).mp
    linarith only [h, logloss, tilt, hkg, close, dloss, delta, tN]

private theorem log_size_small {t : ℝ} (ht : 0 < t) : ∃ M : ℕ, ∀ N ≥ M, ∀ m ≤ N,
    Real.log ((m+1 : ℕ) : ℝ) ≤ t*N := by
  let a := t/2
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨M, hM⟩ := exists_nat_ge ((a-Real.log a)/a)
  refine ⟨M, ?_⟩
  intro N hN m hm
  have hn := (div_le_iff₀ ha).mp (hM.trans (Nat.cast_le.mpr hN))
  have h := Real.log_le_sub_one_of_pos (show 0 < a*((m:ℝ)+1) by positivity)
  rw [Real.log_mul ha.ne' (by positivity)] at h
  push_cast
  dsimp [a] at *
  linarith only [h,hn,mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (by positivity : 0 ≤ t/2)]

universe uE uI uV

/-- Uniform quantitative extraction from any one successful selection. `t` is used for
the input entropy, input size shortage, restriction mass error and allowed subfamily
log loss. All cutoffs precede the underlying types. -/
theorem uniform_selection_bounds (d : ℕ) (hd : 0 < d) {η : ℝ} (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∃ τ : ℝ, 0 < τ ∧ ∃ h₀ ≥ (4 : ℝ), ∃ N₀ : ℕ,
    ∀ {E : Type uE} {I : Type uI} {V : Type uV} [DecidableEq E] [DecidableEq I] [DecidableEq V] [Fintype V]
      (F : Input E I) (b : Rates) (bd : E → Finset V) (J U : Finset V) (host : Finset E) (N c : ℕ),
      N₀ ≤ N → h₀ ≤ b.h → b.degree = b.Λ*b.h^8 → F.slots.card ≤ N → (1-t)*N ≤ (F.slots.card : ℝ) →
      J.card ≤ d*N → (∀ M ∈ F.original, M ⊆ host) → (∀ i ∈ F.slots, ((F.pool i).card : ℝ) ≤ b.degree) →
      (host.card : ℝ) ≤ N*b.degree → U.card ≤ N → (d.choose 2 : ℝ)*c/b.degree ≤ τ →
      (∀ e ∈ host, (bd e).card = d) → (∀ e ∈ host, (bd e ∩ U).card = 1) →
      (∀ v w, v ≠ w → (Greedy.through bd host v ∩ Greedy.through bd host w).card ≤ c) →
      F.slots.card*Real.log b.degree - ((d : ℝ)-1)*N - t*N ≤ Real.log F.original.card →
      ∀ (H : Finset E) (s : Selection F bd J d b.Λ (F.original.card*Real.exp (-(t*N))) H),
        s.Bounds host N b.degree η t := by
  let t := min 1 (η/(2*d+8))
  have ht : 0 < t := lt_min zero_lt_one (div_pos hη (by positivity))
  have ht' : t ≤ 1 := min_le_left ..
  let w := t/(1+d)
  have hw : 0 < w := div_pos ht (by positivity)
  have hw' : w ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [ht', Nat.cast_nonneg (α := ℝ) d])
  let xa := ((d+4)/t - (1+d)*Real.log w)/8
  let h₀ := max 4 (Real.exp xa)
  obtain ⟨N₀, hN₀⟩ := log_size_small ht
  obtain ⟨τ, hτ, entropy⟩ := Entropy.uniform_fixed_cover_entropy.{uE,uV} d hd ht
  refine ⟨t,ht,ht',τ,hτ,h₀,le_max_left ..,N₀,?_⟩
  intro E I V _ _ _ _ F b bd J U host N c hN hh scale hn hm hJ original cap capacity hU small uniform one codeg initial H s
  have tη : (2*d+8)*t ≤ η := by
    simpa [t,mul_comm] using (le_div_iff₀ (show 0 < 2*(d:ℝ)+8 by positivity)).mp (min_le_right 1 (η/(2*d+8)))
  have wloss : (1+d)*w ≤ t := by dsimp [w]; field_simp; norm_num
  have hpos : 0 < b.h := by linarith only [b.hh]
  have hx : xa ≤ Real.log b.h := (Real.le_log_iff_exp_le hpos).mpr ((le_max_right 4 _).trans hh)
  have gg : (d+4)/t ≤ Real.log b.degree - Real.log b.Λ + (1+d)*Real.log w := by
    rw [scale, Real.log_mul b.hΛ.ne' (pow_pos hpos _).ne', Real.log_pow]
    dsimp [xa] at hx; linarith only [hx]
  have fpos : 0 < (F.original.card : ℝ) := Nat.cast_pos.mpr F.nonempty.card_pos
  apply selection_bounds s host ht ht' tη hn hm hJ b.degree_pos b.hΛ (mul_pos fpos (Real.exp_pos _))
    hw hw' original cap capacity (hN₀ N hN _ hn) wloss gg _
    (entropy host bd U N c b.degree hU b.degree_pos small uniform one codeg)
  rw [Real.log_mul fpos.ne' (Real.exp_pos _).ne', Real.log_exp]
  linarith only [initial]

/-- Quantitative Lemma 6 on the physical Bernoulli host given the equally long, common-cover
initial family with the stated entropy. No stochastic or fixed-cover entropy premise remains.
The rate cap `log h ≤ B log N` is the one used in the multi-slot restriction tail. -/
theorem initial_family_to_residual (d : ℕ) (hd : 0 < d) (B : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∃ τ : ℝ, 0 < τ ∧ ∃ h₀ ≥ (4 : ℝ), ∃ N₀ : ℕ,
    ∀ {E : Type uE} {I : Type uI} {V : Type uV} [DecidableEq E] [DecidableEq I] [DecidableEq V] [Fintype V]
      (F : Input E I) (b : Rates) (bd : E → Finset V) (J U : Finset V) (host : Finset E) (N c : ℕ),
      N₀ ≤ N → h₀ ≤ b.h → Real.log b.h ≤ B*Real.log N → b.degree = b.Λ*b.h^8 →
      F.slots.card ≤ N → (1-t)*N ≤ (F.slots.card : ℝ) → J.card ≤ d*N →
      (∀ M ∈ F.original, M ⊆ host ∧ Matching bd M ∧ covered bd M = J) →
      (∀ i, ((F.pool i).card : ℝ) ≤ b.degree) → (host.card : ℝ) ≤ N*b.degree → U.card ≤ N →
      (d.choose 2 : ℝ)*c/b.degree ≤ τ → (∀ e ∈ host, (bd e).card = d) → (∀ e ∈ host, (bd e ∩ U).card = 1) →
      (∀ v w, v ≠ w → (Greedy.through bd host v ∩ Greedy.through bd host w).card ≤ c) →
      F.slots.card*Real.log b.degree - ((d : ℝ)-1)*N - t*N ≤ Real.log F.original.card →
      Bernoulli.prob host b.p (fun H => ¬ ∃ s : Selection F bd J d b.Λ (F.original.card*Real.exp (-(t*N))) H,
        s.Bounds host N b.degree η t) ≤ Real.exp (-((N : ℝ)^(1/3 : ℝ))) := by
  classical
  obtain ⟨t,ht,ht',τ,hτ,h₁,hh₁,N₁,bounds⟩ := uniform_selection_bounds.{uE,uI,uV} d hd hη
  obtain ⟨h₂,_,N₂,mass⟩ := uniform_mass_all_types.{uE,uI} B ht
  refine ⟨t,ht,ht',τ,hτ,max h₁ h₂,hh₁.trans (le_max_left ..),max N₁ N₂,?_⟩
  intro E I V _ _ _ _ F b bd J U host N c hN hh logarithm scale hn hm hJ original cap capacity hU small uniform one codeg initial
  let z := (F.original.card : ℝ)*Real.exp (-(t*N))
  have bds := bounds F b bd J U host N c (le_trans (le_max_left ..) hN) (le_trans (le_max_left ..) hh) scale hn hm hJ
    (fun P hP => (original P hP).1) (fun i _ => cap i) capacity hU small uniform one codeg initial
  have equiv (H : Finset E) : (∃ s : Selection F bd J d b.Λ z H, s.Bounds host N b.degree η t) ↔
      Nonempty (Selection F bd J d b.Λ z H) :=
    ⟨fun ⟨s,_⟩ => ⟨s⟩, fun ⟨s⟩ => ⟨s,bds H s⟩⟩
  change Bernoulli.prob host b.p (fun H => ¬ ∃ s : Selection F bd J d b.Λ z H, s.Bounds host N b.degree η t) ≤ _
  simp_rw [equiv]
  have sub : F.original.biUnion id ⊆ host := by
    intro e he
    obtain ⟨P, hP, he⟩ := Finset.mem_biUnion.mp he
    exact (original P hP).1 he
  apply (failure_on_host F host sub b bd J d z).trans
  apply le_trans _ (mass N (le_trans (le_max_right ..) hN) F b hn (le_trans (le_max_right ..) hh) logarithm scale cap
    F.slots.toList F.slots.nodup_toList F.slots.toList_toFinset)
  rw [← Bernoulli.expect_indicator, ← Bernoulli.expect_indicator]
  apply Bernoulli.expect_mono _ b.hp.le b.hp'
  intro H _
  by_cases good : F.reachesMass b z H
  · have sel := F.selection_of_mass_on bd (fun e he => uniform e (sub he)) (fun M hm => (original M hm).2) b good
    change (if ¬ Nonempty (Selection F bd J d b.Λ z H) then 1 else 0 : ℝ) ≤ if ¬ F.reachesMass b z H then 1 else 0
    simp [good, sel]
  · change _ ≤ if ¬ F.reachesMass b z H then 1 else 0
    simp [good]
    split_ifs <;> norm_num

end DesignThresholds.Shared.Restriction.Input
