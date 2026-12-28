module

public import DesignThresholds.Shared.SelectionEntropy
public import DesignThresholds.Shared.GreedyEntropy

@[expose] public section

/-! Forbidden-vertex trimming in the initial matching entropy estimate of Lemma 6. -/

namespace DesignThresholds.Shared

variable {E I V : Type*} [DecidableEq E] [DecidableEq I] [DecidableEq V]

/-- The initial family obtained from `W` by deleting edges meeting `Z` and selecting
one size and one covered set. Each output has a preimage in `W`. -/
structure Trimmed (bd : E → Finset V) (W : Finset (Finset E)) (vertices Z : Finset V)
    (m : ℕ) (J : Finset V) (A : Finset (Finset E)) : Prop where
  live : A.Nonempty
  inside : J ⊆ vertices
  disjoint : Disjoint J Z
  words : ∀ P ∈ A, (∃ T ∈ W, avoids bd Z T = P) ∧ Matching bd P ∧ P.card = m ∧ covered bd P = J

/-- Finite loss, with `η` freely chosen before the host. Choosing the complement of `J`
charges at most `2*d*γ*N` omitted vertices. The powers of `D` lost with deleted edges
cancel in the entropy per surviving edge. -/
theorem trimmed_entropy (bd : E → Finset V) (Z vertices : Finset V) (W : Finset (Finset E))
    (hne : W.Nonempty) (H : Finset E) (slot : E → I) (U : Finset I) {u d N : ℕ} {D γ η δ : ℝ}
    (hD : 0 < D) (hγ : γ ≤ 1/2) (hη : 0 < η) (hη' : η ≤ 1)
    (host : ∀ P ∈ W, P ⊆ H) (slots : ∀ P ∈ W, P.image slot ⊆ U)
    (uniq : ∀ P ∈ W, Set.InjOn slot P) (size : ∀ P ∈ W, P.card = u)
    (pack : ∀ P ∈ W, Matching bd P) (hd : ∀ e ∈ H, (bd e).card = d)
    (inside : ∀ e ∈ H, bd e ⊆ vertices) (cap : ∀ i ∈ U, ((H.filter (fun e => slot e = i)).card : ℝ) ≤ D)
    (hU : U.card ≤ N) (hV : vertices.card ≤ d*N) (hZ : (Z.card : ℝ) ≤ γ*N)
    (hu : (1-γ)*N ≤ (u : ℝ))
    (entropy : u*Real.log D - ((d : ℝ)-1)*N - δ*N ≤ Real.log W.card) :
    ∃ m ≤ u, ∃ J A, Trimmed bd W vertices Z m J A ∧ J.card = m*d ∧
      (1-2*γ)*N ≤ (m : ℝ) ∧
      m*Real.log D - ((d : ℝ)-1)*N - (δ + (1+d)*η + γ*(1-(1+2*d)*Real.log η))*N ≤ Real.log A.card := by
  classical
  obtain ⟨l,hl,J,hJ,A,hnA,hdj,jcard,words,cnt⟩ := exists_initial_family bd Z vertices W hne H slot U u d ⌊D⌋₊
    host slots uniq size pack hd inside (fun i hi => Nat.le_floor (cap i hi))
  have zpos : 0 < (Z.card : ℝ)+1 := by positivity
  have jc := Finset.card_le_card hJ
  have hcc := Nat.choose_pos jc
  have hslotc : 0 < U.card.choose l := by
    by_contra! hz
    rw [Nat.le_zero.mp hz] at cnt
    simp at cnt
    exact hne.ne_empty cnt
  have lU := Nat.le_of_not_gt (fun h => hslotc.ne' (Nat.choose_eq_zero_of_lt h))
  have cap' := pow_le_pow_left₀ (Nat.cast_nonneg (⌊D⌋₊)) (Nat.floor_le hD.le) l
  have lc : (l : ℝ) ≤ γ*N := (Nat.cast_le.mpr hl).trans hZ
  have lu : l ≤ u := by
    exact_mod_cast (show (l : ℝ) ≤ u by nlinarith only [lc, hu, mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg (α := ℝ) N)])
  have ms : (1-2*γ)*N ≤ ((u-l : ℕ) : ℝ) := by rw [Nat.cast_sub lu]; linarith only [lc,hu]
  refine ⟨u-l, Nat.sub_le _ _, J, A, ⟨hnA,hJ,hdj,words⟩,jcard,ms,?_⟩
  have cPos : 0 < (vertices.card.choose J.card : ℝ) := Nat.cast_pos.mpr hcc
  have lPos : 0 < (U.card.choose l : ℝ) := Nat.cast_pos.mpr hslotc
  have aPos : 0 < (A.card : ℝ) := Nat.cast_pos.mpr hnA.card_pos
  have c : (W.card : ℝ) ≤ (Z.card+1 : ℝ) * (vertices.card.choose J.card) * ((U.card.choose l)*D^l) * A.card := by
    exact (Nat.cast_le.mpr cnt).trans (by push_cast; gcongr)
  have logs := Real.log_le_log (Nat.cast_pos.mpr hne.card_pos) c
  rw [Real.log_mul (by positivity) aPos.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul zpos.ne' cPos.ne', Real.log_mul lPos.ne' (pow_pos hD _).ne', Real.log_pow] at logs
  have omitted : ((vertices.card-J.card : ℕ) : ℝ) ≤ 2*d*γ*N := by
    rw [Nat.cast_sub jc, jcard, Nat.cast_mul]
    have vc : (vertices.card : ℝ) ≤ d*N := by exact_mod_cast hV
    nlinarith only [vc, mul_le_mul_of_nonneg_right ms (Nat.cast_nonneg (α := ℝ) d)]
  have sl := Restriction.Input.log_choose_le _ _ lU hη
  have vl := Restriction.Input.log_choose_le vertices.card (vertices.card-J.card) (Nat.sub_le _ _) hη
  rw [Nat.choose_symm jc] at vl
  have hlog := Real.log_nonpos hη.le hη'
  have one := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+η)
  have pos := Real.log_nonneg (show 1 ≤ 1+η by linarith)
  have vz := Real.log_le_sub_one_of_pos zpos
  have vlim : (vertices.card : ℝ) ≤ d*N := by exact_mod_cast hV
  have slim : (U.card : ℝ) ≤ N := by exact_mod_cast hU
  have vη := mul_le_mul vlim (show Real.log (1+η) ≤ η by linarith) pos (by positivity : 0 ≤ (d : ℝ)*N)
  have sη := mul_le_mul slim (show Real.log (1+η) ≤ η by linarith) pos (Nat.cast_nonneg _)
  rw [Nat.cast_sub lu]
  linarith only [entropy, logs, vl, sl, vz, hZ, vη, sη,
    mul_le_mul_of_nonpos_right lc hlog, mul_le_mul_of_nonpos_right omitted hlog]

universe uE uI uV

/-- Uniform initial entropy after trimming. For any requested error `ε`, the same `γ₀`
and input entropy error `ε/3` work for all host and slot types, every positive real degree
cap, all orders, and every smaller `γ`. No lower bound on `N` is needed for this step. -/
theorem uniform_trimmed_entropy (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1/2 ∧
    ∀ {E : Type uE} {I : Type uI} {V : Type uV} [DecidableEq E] [DecidableEq I] [DecidableEq V]
      (bd : E → Finset V) (Z vertices : Finset V) (W : Finset (Finset E)) (_ : W.Nonempty)
      (H : Finset E) (slot : E → I) (U : Finset I) {u N : ℕ} {D γ : ℝ},
      0 < D → γ ≤ γ₀ → (∀ P ∈ W, P ⊆ H) → (∀ P ∈ W, P.image slot ⊆ U) →
      (∀ P ∈ W, Set.InjOn slot P) → (∀ P ∈ W, P.card = u) → (∀ P ∈ W, Matching bd P) →
      (∀ e ∈ H, (bd e).card = d) → (∀ e ∈ H, bd e ⊆ vertices) →
      (∀ i ∈ U, ((H.filter (fun e => slot e = i)).card : ℝ) ≤ D) →
      U.card ≤ N → vertices.card ≤ d*N → (Z.card : ℝ) ≤ γ*N → (1-γ)*N ≤ (u : ℝ) →
      u*Real.log D - ((d : ℝ)-1)*N - ε/3*N ≤ Real.log W.card →
      ∃ m ≤ u, ∃ J A, Trimmed bd W vertices Z m J A ∧ J.card = m*d ∧
        (1-2*γ)*N ≤ (m : ℝ) ∧ m*Real.log D - ((d : ℝ)-1)*N - ε*N ≤ Real.log A.card := by
  let η := min 1 (ε/(3*(1+d)))
  have hd : 0 < 3*(1+(d : ℝ)) := by positivity
  have hη : 0 < η := lt_min zero_lt_one (div_pos hε hd)
  have hη' : η ≤ 1 := min_le_left ..
  have hηcost := (le_div_iff₀ hd).mp (min_le_right 1 (ε/(3*(1+(d : ℝ)))))
  change η * (3*(1+(d : ℝ))) ≤ ε at hηcost
  let B := 1-(1+2*(d : ℝ))*Real.log η
  have hB : 0 < B := by
    dsimp [B]
    linarith only [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 1+2*(d : ℝ)) (Real.log_nonpos hη.le hη'), (zero_lt_one : (0:ℝ) < 1)]
  let γ₀ := min (1/2) (ε/(3*B))
  have hγ : 0 < γ₀ := lt_min (by norm_num) (div_pos hε (by positivity))
  refine ⟨γ₀, hγ, min_le_left .., ?_⟩
  intro E I V _ _ _ bd Z vertices W hne H slot U u N D γ hD hγ' host slots uniq size pack hd' inside cap hU hV hZ hu entropy
  have hgb := (le_div_iff₀ (show 0 < 3*B by positivity)).mp (hγ'.trans (min_le_right _ _))
  have budget : ε/3+(1+d)*η+γ*B ≤ ε := by linarith only [hηcost, hgb]
  obtain ⟨m,hm,J,A,hA,hJ,hs,hl⟩ := trimmed_entropy bd Z vertices W hne H slot U hD
    (hγ'.trans (min_le_left ..)) hη hη' host slots uniq size pack hd' inside cap hU hV hZ hu entropy
  refine ⟨m,hm,J,A,hA,hJ,hs,?_⟩
  change _ - (ε/3+(1+d)*η+γ*B)*N ≤ Real.log A.card at hl
  linarith only [hl, mul_le_mul_of_nonneg_right budget (Nat.cast_nonneg (α := ℝ) N)]

/-- The initial entropy equation at TeX lines 350–371 from the stochastic input that
at least half the greedy history mass has the displayed branching envelope. Both
uniform constants precede the host. Slot labels here are the actual incident vertices. -/
theorem initial_entropy_from_paths (d : ℕ) (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1/2 ∧ ∃ N₀ : ℕ,
    ∀ {E : Type uE} {V : Type uV} [DecidableEq E] [DecidableEq V]
      (bd : E → Finset V) (Z vertices U : Finset V) (H : Finset E) (slot : E → V)
      {N u : ℕ} {D γ : ℝ}, N₀ ≤ N → u ≤ N → 0 < D → γ ≤ γ₀ →
      U.card ≤ N → vertices.card ≤ d*N → (Z.card : ℝ) ≤ γ*N → (1-γ)*N ≤ (u : ℝ) →
      (∀ e ∈ H, (bd e).card = d) → (∀ e ∈ H, bd e ⊆ vertices) →
      (∀ e ∈ H, slot e ∈ U ∧ slot e ∈ bd e) → (∀ i ∈ U, ((H.filter (fun e => slot e = i)).card : ℝ) ≤ D) →
      ∀ paths : Finset (List E), paths ⊆ Greedy.histories bd H u → (∀ l ∈ paths, l.length = u) →
      (∀ l ∈ paths, ∀ j < u, (Real.exp (-ε/6)*D) * ((N-j : ℕ) : ℝ) * (((N-j : ℕ) : ℝ)/N)^(d-1) ≤
        (Greedy.remaining bd H (l.take j)).card) → (1/2 : ℝ) ≤ ∑ l ∈ paths, Greedy.historyWeight bd H l →
      ∃ m ≤ u, ∃ J A, Trimmed bd (paths.image List.toFinset) vertices Z m J A ∧ J.card = m*d ∧
        (1-2*γ)*N ≤ (m : ℝ) ∧ m*Real.log D - ((d : ℝ)-1)*N - ε*N ≤ Real.log A.card := by
  obtain ⟨γ₀, hγ₀, hgmax, trim⟩ := uniform_trimmed_entropy.{uE,uV,uV} d hε
  obtain ⟨M, hM⟩ := exists_nat_ge ((6*Real.log 2)/ε)
  refine ⟨γ₀,hγ₀,hgmax,max 1 M,?_⟩
  intro E V _ _ bd Z vertices U H slot N u D γ hN hu hD hγ hU hV hZ size dense inside incident cap paths good lengths branch mass
  have hn : 0 < N := by omega
  have hpaths : paths.Nonempty := by
    by_contra! hempty
    simp [hempty] at mass
    norm_num at mass
  have occ (e) (he : e ∈ H) : (bd e).Nonempty := ⟨_, (incident e he).2⟩
  obtain ⟨geom,count⟩ := Greedy.initial_entropy_of_branching bd hn hu paths good lengths occ
    (mul_pos (Real.exp_pos _) hD) (show 0 < (1/2 : ℝ) by norm_num) branch mass
  refine trim bd Z vertices _ (hpaths.image _) H slot U hD hγ (fun P hp => (geom P hp).1) ?_ ?_
    (fun P hp => (geom P hp).2.1) (fun P hp => (geom P hp).2.2) dense inside cap hU hV hZ size ?_
  · intro P hp i hi
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi
    exact (incident e ((geom P hp).1 he)).1
  · intro P hp e he f hf eq
    exact (geom P hp).2.2 he hf (incident e ((geom P hp).1 he)).2 (eq ▸ (incident f ((geom P hp).1 hf)).2)
  · have hconst : 6*Real.log 2 ≤ (N : ℝ)*ε := (div_le_iff₀ hε).mp
        (hM.trans (Nat.cast_le.mpr (le_trans (le_max_right 1 M) hN)))
    have hlog : Real.log (1/2 : ℝ) = -Real.log 2 := by rw [one_div,Real.log_inv]
    simp only [Real.log_mul (Real.exp_pos _).ne' hD.ne', Real.log_exp, hlog,
      Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one] at count
    linarith only [count, hconst, mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) hε.le]

end DesignThresholds.Shared
