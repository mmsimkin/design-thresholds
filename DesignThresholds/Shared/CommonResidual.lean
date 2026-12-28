module

public import DesignThresholds.Shared.Restriction
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-! Common residual extraction in §5 after fixing the nonoptional positions. -/

namespace DesignThresholds.Shared

private theorem exists_weighted_fiber {α β : Type*} [DecidableEq β] (A : Finset α)
    (hA : A.Nonempty) (key : α → β) (keys : Finset β) (hto : ∀ a ∈ A, key a ∈ keys)
    (w : α → ℝ) (hw : ∀ a ∈ A, 0 ≤ w a) :
    ∃ b ∈ keys, (A.filter (fun a => key a = b)).Nonempty ∧
      ∑ a ∈ A, w a ≤ keys.card * ∑ a ∈ A.filter (fun a => key a = b), w a := by
  let mass := fun b => ∑ a ∈ A.filter (fun a => key a = b), w a
  obtain ⟨b, hb, hmax⟩ := (A.image key).exists_max_image mass (hA.image key)
  obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp hb
  have himage : A.image key ⊆ keys := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    exact hto x hx
  have hmass : 0 ≤ mass b :=
    Finset.sum_nonneg fun a' ha' => hw a' (Finset.mem_filter.mp ha').1
  refine ⟨b, himage hb, ⟨a, Finset.mem_filter.mpr ⟨ha, hab⟩⟩, ?_⟩
  calc
    ∑ a ∈ A, w a = ∑ c ∈ A.image key, mass c :=
      (Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem key hx) w).symm
    _ ≤ ∑ _c ∈ A.image key, mass b := Finset.sum_le_sum hmax
    _ = (A.image key).card * mass b := by simp [nsmul_eq_mul]
    _ ≤ keys.card * mass b := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card himage)) hmass

/-- The first two pigeonhole choices in §5. The initial weight has one factor
of Λ per nonoptional position. Selecting the count and then its locations
costs at most (|slots|+1) choose(|slots|, |L|). The statement allows Λ = 0. -/
theorem exists_location_class {E I : Type*} [DecidableEq I]
    (A : Finset (Finset E)) (hA : A.Nonempty) (slots : Finset I) (slot : E → I)
    (hslots : ∀ P ∈ A, P.image slot ⊆ slots) (hinj : ∀ P ∈ A, Set.InjOn slot P)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ L ⊆ slots, ∃ B : Finset (Finset E),
      B = A.filter (fun P => slots \ P.image slot = L) ∧ B.Nonempty ∧
      (∀ P ∈ B, P.card + L.card = slots.card) ∧
      ∑ P ∈ A, Λ ^ (slots \ P.image slot).card ≤
        (slots.card + 1 : ℕ) * ((slots.card.choose L.card : ℝ) * (B.card * Λ ^ L.card)) := by
  let loc := fun P : Finset E => slots \ P.image slot
  let w := fun P => Λ ^ (loc P).card
  have hw : ∀ P ∈ A, 0 ≤ w P := fun _ _ => pow_nonneg hΛ _
  obtain ⟨k, _, hC, hk⟩ := exists_weighted_fiber A hA (fun P => (loc P).card)
    (Finset.range (slots.card + 1)) (fun _ _ => Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.card_le_card Finset.sdiff_subset))) w hw
  let C := A.filter (fun P => (loc P).card = k)
  obtain ⟨L, hL, hB, hloss⟩ := exists_weighted_fiber C hC loc (slots.powersetCard k)
    (fun _ hP => Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, (Finset.mem_filter.mp hP).2⟩)
    w (fun P hP => hw P (Finset.mem_filter.mp hP).1)
  obtain ⟨hLsub, hLcard⟩ := Finset.mem_powersetCard.mp hL
  let B := C.filter (fun P => loc P = L)
  have hBdef : B = A.filter (fun P => loc P = L) := by
    ext P
    simp only [B, C, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 ▸ hLcard⟩, h.2⟩⟩
  refine ⟨L, hLsub, B, hBdef, hB, ?_, ?_⟩
  · intro P hP
    rw [hBdef] at hP
    obtain ⟨hPA, hloc⟩ := Finset.mem_filter.mp hP
    have := Finset.card_sdiff_add_card_eq_card (hslots P hPA)
    rw [← Finset.card_image_of_injOn (hinj P hPA), Nat.add_comm, ← hloc]
    exact this
  · have hsum : ∑ P ∈ B, w P = B.card * Λ ^ L.card := by
      calc
        ∑ P ∈ B, w P = ∑ _P ∈ B, Λ ^ L.card := Finset.sum_congr rfl fun P hP => by
          rw [show w P = Λ ^ (loc P).card from rfl, (Finset.mem_filter.mp hP).2]
        _ = _ := by simp [nsmul_eq_mul]
    change (∑ P ∈ C, w P) ≤ _ * ∑ P ∈ B, w P at hloss
    rw [hsum, Finset.card_powersetCard, ← hLcard] at hloss
    rw [Finset.card_range] at hk
    exact hk.trans (mul_le_mul_of_nonneg_left hloss (Nat.cast_nonneg _))

variable {E V : Type*} [DecidableEq E] [DecidableEq V] (bd : E → Finset V)

/-- The empty activation certifies that all visible and deleted edges belong to
one matching inside the original covered set. -/
theorem terminal_matching {J : Finset V} {R Q P : Finset E}
    (h : Terminal bd J R Q P) :
    Matching bd (Q ∪ P) ∧ covered bd (Q ∪ P) ⊆ J := by
  obtain ⟨M, hM, hJ, hsub, _⟩ := h ∅ (Finset.empty_subset _)
  rw [Finset.sdiff_empty] at hsub
  refine ⟨matching_subset bd hM hsub, ?_⟩
  rw [← hJ]
  exact Finset.biUnion_subset_biUnion_of_subset_left bd hsub

/-- Exact geometry of a single terminal word. The formula for the visible
boundary uses the matching property as well as disjoint edge identities. -/
theorem terminal_geometry {J : Finset V} {R Q P : Finset E}
    (h : Terminal bd J R Q P) (hQP : Disjoint Q P) :
    let K := J \ covered bd (Q ∪ P)
    Disjoint K (covered bd P) ∧ Disjoint (covered bd Q) (covered bd P) ∧
      covered bd P = J \ (K ∪ covered bd Q) := by
  dsimp only
  obtain ⟨hm, hc⟩ := terminal_matching bd h
  have hdis : Disjoint (covered bd Q) (covered bd P) := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨e, he, hev⟩ := (mem_covered bd).mp hv
    obtain ⟨f, hf, hfv⟩ := (mem_covered bd).mp hw
    have hef := hm (Finset.mem_union_left P he) (Finset.mem_union_right Q hf) hev hfv
    exact Finset.disjoint_left.mp hQP he (hef ▸ hf)
  rw [covered_union] at hc ⊢
  constructor
  · exact Finset.disjoint_left.mpr fun _ hv hp =>
      (Finset.mem_sdiff.mp hv).2 (Finset.mem_union_right _ hp)
  refine ⟨hdis, ?_⟩
  ext v
  simp only [Finset.mem_sdiff, Finset.mem_union]
  constructor
  · intro hp
    exact ⟨hc (Finset.mem_union_right _ hp), fun h' => h'.elim
      (fun hK => hK.2 (Or.inr hp)) (fun hQ => Finset.disjoint_left.mp hdis hQ hp)⟩
  · rintro ⟨hv, h'⟩
    by_contra hp
    exact h' (Or.inl ⟨hv, fun hcov => hcov.elim (fun hQ => h' (Or.inr hQ)) hp⟩)

omit [DecidableEq E] in
/-- Cardinality of the boundary of a uniform matching, including the empty matching. -/
theorem card_covered_matching {M : Finset E} {d : ℕ} (hm : Matching bd M)
    (hd : ∀ e ∈ M, (bd e).card = d) : (covered bd M).card = M.card * d := by
  have hdis : (M : Set E).PairwiseDisjoint bd := by
    intro e he f hf hne
    exact Finset.disjoint_left.mpr fun _ hev hfv => hne (hm he hf hev hfv)
  rw [covered, Finset.card_biUnion hdis, Finset.sum_const_nat hd]

/-- A nonempty family of equally long terminal words on a uniform hypergraph
has a nonempty residual class with a common visible boundary. The precise
pigeonhole loss is at most choose(|J|, |K|), even if there are no stars. -/
theorem exists_common_residual_on {J : Finset V} {R Q : Finset E} {A : Finset (Finset E)}
    {d m : ℕ} (hA : A.Nonempty)
    (hterm : ∀ P ∈ A, Terminal bd J R Q P) (hdis : ∀ P ∈ A, Disjoint Q P)
    (hsize : ∀ P ∈ A, P.card = m) (hd : ∀ P ∈ A, ∀ e ∈ Q ∪ P, (bd e).card = d) :
    ∃ (K : Finset V) (B : Finset (Finset E)),
      B = A.filter (fun P => J \ covered bd (Q ∪ P) = K) ∧ B.Nonempty ∧
      K ⊆ J ∧ K.card = J.card - (Q.card + m) * d ∧
      A.card ≤ B.card * J.card.choose K.card ∧
      ∀ P ∈ B, Matching bd P ∧ Disjoint K (covered bd P) ∧
        Disjoint (covered bd Q) (covered bd P) ∧
        covered bd P = J \ (K ∪ covered bd Q) ∧ Activates bd R P K := by
  let key := fun P : Finset E => J \ covered bd (Q ∪ P)
  let fiber := fun K => A.filter (fun P => key P = K)
  let size := J.card - (Q.card + m) * d
  have hcard : ∀ P ∈ A, (key P).card = size := by
    intro P hP
    obtain ⟨hm, hc⟩ := terminal_matching bd (hterm P hP)
    dsimp only [key, size]
    rw [Finset.card_sdiff_of_subset hc, card_covered_matching bd hm (hd P hP),
      Finset.card_union_of_disjoint (hdis P hP), hsize P hP]
  have himage : A.image key ⊆ J.powersetCard size := by
    intro K hK
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hK
    exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, hcard P hP⟩
  obtain ⟨K, hK, hmax⟩ := (A.image key).exists_max_image (fun K => (fiber K).card)
    (hA.image key)
  obtain ⟨P₀, hP₀, hkey⟩ := Finset.mem_image.mp hK
  obtain ⟨hKJ, hKsize⟩ := Finset.mem_powersetCard.mp (himage hK)
  refine ⟨K, fiber K, rfl, ⟨P₀, Finset.mem_filter.mpr ⟨hP₀, hkey⟩⟩, hKJ, hKsize, ?_, ?_⟩
  · calc
      A.card ≤ (fiber K).card * (A.image key).card :=
        Finset.card_le_mul_card_image A _ hmax
      _ ≤ (fiber K).card * (J.powersetCard size).card := Nat.mul_le_mul_left _ (Finset.card_le_card himage)
      _ = _ := by rw [Finset.card_powersetCard, hKsize]
  · intro P hP
    obtain ⟨hPA, hPK⟩ := Finset.mem_filter.mp hP
    obtain ⟨hm, _⟩ := terminal_matching bd (hterm P hPA)
    obtain ⟨hk, hqp, hcov⟩ := terminal_geometry bd (hterm P hPA) (hdis P hPA)
    rw [← hPK]
    exact ⟨matching_subset bd hm Finset.subset_union_right, hk, hqp, hcov,
      extract bd (hterm P hPA) (hdis P hPA)⟩

/-- Specialization to a globally uniform boundary representation. -/
theorem exists_common_residual {J : Finset V} {R Q : Finset E} {A : Finset (Finset E)}
    {d m : ℕ} (hA : A.Nonempty)
    (hterm : ∀ P ∈ A, Terminal bd J R Q P) (hdis : ∀ P ∈ A, Disjoint Q P)
    (hsize : ∀ P ∈ A, P.card = m) (hd : ∀ e, (bd e).card = d) :
    ∃ (K : Finset V) (B : Finset (Finset E)),
      B = A.filter (fun P => J \ covered bd (Q ∪ P) = K) ∧ B.Nonempty ∧
      K ⊆ J ∧ K.card = J.card - (Q.card + m) * d ∧
      A.card ≤ B.card * J.card.choose K.card ∧
      ∀ P ∈ B, Matching bd P ∧ Disjoint K (covered bd P) ∧
        Disjoint (covered bd Q) (covered bd P) ∧
        covered bd P = J \ (K ∪ covered bd Q) ∧ Activates bd R P K :=
  exists_common_residual_on bd hA hterm hdis hsize (fun _ _ e _ => hd e)

/-- The full deterministic pigeonholing loss on terminal words in Lemma 6.
The slot set has the size of an original matching covering J. -/
theorem Restriction.Run.weighted_common_residual_on {I : Type*} [DecidableEq I]
    {J : Finset V} {R Q : Finset E} {original A : Finset (Finset E)}
    {slots : Finset I} {slot : E → I} (run : Restriction.Run slot R original slots Q A)
    (hA : A.Nonempty) {d : ℕ} (hd : ∀ e ∈ original.biUnion id, (bd e).card = d)
    (initial : ∀ M ∈ original, Matching bd M ∧ covered bd M = J ∧
      M.image slot = slots ∧ Set.InjOn slot M) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ L ⊆ slots, ∃ K ⊆ J, ∃ B : Finset (Finset E), B ⊆ A ∧ B.Nonempty ∧
      K.card = (L.card - Q.card) * d ∧
      (∑ P ∈ A, Λ ^ (slots \ P.image slot).card) ≤
        (slots.card + 1 : ℕ) * ((slots.card.choose L.card : ℝ) *
          ((B.card * (J.card.choose K.card : ℝ)) * Λ ^ L.card)) ∧
      ∀ P ∈ B, slots \ P.image slot = L ∧ P.card + L.card = slots.card ∧
        Matching bd P ∧ Disjoint K (covered bd P) ∧ Disjoint (covered bd Q) (covered bd P) ∧
        covered bd P = J \ (K ∪ covered bd Q) ∧ Activates bd R P K := by
  have parent : ∀ P ∈ A, ∃ M ∈ original, P ⊆ M := by
    intro P hP
    obtain ⟨M, hM, hsub, _⟩ := (run.invariant P hP).2 ∅ (Finset.empty_subset P) (by simp)
    rw [Finset.sdiff_empty] at hsub
    exact ⟨M, hM, Finset.subset_union_right.trans hsub⟩
  have hslots : ∀ P ∈ A, P.image slot ⊆ slots := by
    intro P hP
    obtain ⟨M, hM, hsub⟩ := parent P hP
    rw [← (initial M hM).2.2.1]
    exact Finset.image_mono slot hsub
  have hinj := run.uniqueSlots (fun M hM => (initial M hM).2.2.2)
  have hterm : ∀ P ∈ A, Terminal bd J R Q P := fun P hP =>
    run.terminal (fun M hM => ⟨(initial M hM).1, (initial M hM).2.1⟩) hP
      (fun e he => hslots P hP (Finset.mem_image_of_mem slot he))
  have hdis := fun P (hP : P ∈ A) => (run.invariant P hP).1
  obtain ⟨P₀, hP₀⟩ := hA.exists_mem
  obtain ⟨M, hM, _⟩ := parent P₀ hP₀
  obtain ⟨hm, hj, him, hi⟩ := initial M hM
  have hJ : J.card = slots.card * d := by
    rw [← hj, card_covered_matching bd hm (fun e he => hd e (Finset.mem_biUnion.mpr ⟨M,hM,he⟩)), ← him, Finset.card_image_of_injOn hi]
  obtain ⟨L, hL, C, hCdef, hC, hsize, hmass⟩ :=
    exists_location_class A hA slots slot hslots hinj hΛ
  have hCA : C ⊆ A := hCdef ▸ Finset.filter_subset _ _
  obtain ⟨K, B, hBdef, hB, hK, hKsize, hcount, hgeom⟩ :=
    exists_common_residual_on bd hC (fun P hP => hterm P (hCA hP))
      (fun P hP => hdis P (hCA hP))
      (m := slots.card - L.card) (fun P hP => by have := hsize P hP; omega) (by
        intro P hP e he
        obtain ⟨T,hT,sub,_⟩ := (run.invariant P (hCA hP)).2 ∅ (Finset.empty_subset _) (by simp)
        rw [Finset.sdiff_empty] at sub
        exact hd e (Finset.mem_biUnion.mpr ⟨T,hT,sub he⟩))
  have hBC : B ⊆ C := hBdef ▸ Finset.filter_subset _ _
  have hLle := Finset.card_le_card hL
  refine ⟨L, hL, K, hK, B, hBC.trans hCA, hB, ?_, ?_, ?_⟩
  · rw [hKsize, hJ, ← Nat.sub_mul]
    congr 1
    omega
  · have hcount' : (C.card : ℝ) ≤ B.card * (J.card.choose K.card : ℝ) := by exact_mod_cast hcount
    exact hmass.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcount' (pow_nonneg hΛ _))
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  · intro P hP
    have hloc := hBC hP
    rw [hCdef] at hloc
    exact ⟨(Finset.mem_filter.mp hloc).2, hsize P (hBC hP), hgeom P hP⟩

/-- Specialization of the deterministic restriction to a globally uniform representation. -/
theorem Restriction.Run.weighted_common_residual {I : Type*} [DecidableEq I]
    {J : Finset V} {R Q : Finset E} {original A : Finset (Finset E)}
    {slots : Finset I} {slot : E → I} (run : Restriction.Run slot R original slots Q A)
    (hA : A.Nonempty) {d : ℕ} (hd : ∀ e, (bd e).card = d)
    (initial : ∀ M ∈ original, Matching bd M ∧ covered bd M = J ∧
      M.image slot = slots ∧ Set.InjOn slot M) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ L ⊆ slots, ∃ K ⊆ J, ∃ B : Finset (Finset E), B ⊆ A ∧ B.Nonempty ∧
      K.card = (L.card - Q.card) * d ∧
      (∑ P ∈ A, Λ ^ (slots \ P.image slot).card) ≤
        (slots.card + 1 : ℕ) * ((slots.card.choose L.card : ℝ) *
          ((B.card * (J.card.choose K.card : ℝ)) * Λ ^ L.card)) ∧
      ∀ P ∈ B, slots \ P.image slot = L ∧ P.card + L.card = slots.card ∧
        Matching bd P ∧ Disjoint K (covered bd P) ∧ Disjoint (covered bd Q) (covered bd P) ∧
        covered bd P = J \ (K ∪ covered bd Q) ∧ Activates bd R P K :=
  run.weighted_common_residual_on bd hA (fun e _ => hd e) initial hΛ

end DesignThresholds.Shared
