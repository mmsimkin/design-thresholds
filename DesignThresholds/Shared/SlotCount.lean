module

public import DesignThresholds.Shared.CommonResidual
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! Finite word counts at fixed or variable slots and the loss from deleting
edges meeting forbidden vertices in the initial matching family, §5. -/
namespace DesignThresholds.Shared

variable {E V I : Type*} [DecidableEq E] [DecidableEq I]

/-- At fixed occupied slots a word chooses one edge at each slot. -/
theorem fixed_slots_count (W : Finset (Finset E)) (H : Finset E) (slot : E → I)
    (K : Finset I) (host : ∀ P ∈ W, P ⊆ H)
    (slots : ∀ P ∈ W, P.image slot = K) (uniq : ∀ P ∈ W, Set.InjOn slot P) :
    W.card ≤ ∏ i ∈ K, (H.filter (fun e => slot e = i)).card := by
  classical
  let assignments := Fintype.piFinset (fun i : K => H.filter (fun e => slot e = i.val))
  let words := assignments.image (fun g => Finset.univ.image g)
  have hsub : W ⊆ words := by
    intro P hp
    have hex (i : K) : ∃ e ∈ P, slot e = i.val := by
      apply Finset.mem_image.mp
      rw [slots P hp]
      exact i.prop
    choose g hg hslot using hex
    refine Finset.mem_image.mpr ⟨g, Fintype.mem_piFinset.mpr (fun i =>
      Finset.mem_filter.mpr ⟨host P hp (hg i), hslot i⟩), ?_⟩
    ext e
    constructor
    · rintro he
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      exact hg i
    · intro he
      have hi : slot e ∈ K := slots P hp ▸ Finset.mem_image_of_mem slot he
      let i : K := ⟨slot e, hi⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, uniq P hp (hg i) he (hslot i)⟩
  calc
    _ ≤ words.card := Finset.card_le_card hsub
    _ ≤ assignments.card := Finset.card_image_le
    _ = _ := by
      simp only [assignments, Fintype.card_piFinset, Finset.univ_eq_attach]
      exact Finset.prod_attach K (fun i => (H.filter (fun e => slot e = i)).card)

/-- For a fixed number of occupied slots, retain the binomial factor. -/
theorem variable_slots_count (W : Finset (Finset E)) (H : Finset E) (slot : E → I)
    (U : Finset I) (l D : ℕ) (host : ∀ P ∈ W, P ⊆ H)
    (slots : ∀ P ∈ W, P.image slot ⊆ U) (uniq : ∀ P ∈ W, Set.InjOn slot P)
    (size : ∀ P ∈ W, P.card = l) (cap : ∀ i ∈ U, (H.filter (fun e => slot e = i)).card ≤ D) :
    W.card ≤ U.card.choose l * D^l := by
  let key := fun P : Finset E => P.image slot
  have maps (P) (hp : P ∈ W) : key P ∈ U.powersetCard l :=
    Finset.mem_powersetCard.mpr ⟨slots P hp, (Finset.card_image_of_injOn (uniq P hp)).trans (size P hp)⟩
  rw [← Finset.card_powersetCard, Nat.mul_comm]
  apply Finset.card_le_mul_card_image_of_maps_to (f := key) maps
  intro L hL
  obtain ⟨hLU, hl⟩ := Finset.mem_powersetCard.mp hL
  calc
    _ ≤ ∏ i ∈ L, (H.filter (fun e => slot e = i)).card := fixed_slots_count _ H slot L
      (fun P hp => host P (Finset.mem_filter.mp hp).1) (fun _ hp => (Finset.mem_filter.mp hp).2)
      (fun P hp => uniq P (Finset.mem_filter.mp hp).1)
    _ ≤ ∏ _i ∈ L, D := Finset.prod_le_prod (fun i hi => cap i (hLU hi))
    _ = D^l := by simp [hl]

variable [DecidableEq V]

def avoids (bd : E → Finset V) (Z : Finset V) (P : Finset E) : Finset E :=
  P.filter (fun e => Disjoint (bd e) Z)

/-- Each removed edge needs its own forbidden vertex, including when Z is empty. -/
theorem erased_le_forbidden (bd : E → Finset V) (Z : Finset V) (P : Finset E)
    (hm : Matching bd P) : (P \ avoids bd Z P).card ≤ Z.card := by
  classical
  have witness (e) (he : e ∈ P \ avoids bd Z P) : ∃ v ∈ bd e, v ∈ Z := by
    obtain ⟨hep, hbad⟩ := Finset.mem_sdiff.mp he
    exact Finset.not_disjoint_iff.mp (fun hd => hbad (Finset.mem_filter.mpr ⟨hep, hd⟩))
  choose w hw hz using witness
  apply Finset.card_le_card_of_injective (f := fun e => ⟨w e.val e.prop, hz e.val e.prop⟩)
  intro e f hef
  apply Subtype.ext
  have heq := congrArg Subtype.val hef
  change w e.val e.prop = w f.val f.prop at heq
  exact hm (Finset.mem_sdiff.mp e.prop).1 (Finset.mem_sdiff.mp f.prop).1 (hw e.val e.prop)
    (by rw [heq]; exact hw f.val f.prop)

/-- Count original words above one pruned word by recording lost slots and their symbols. -/
theorem forbidden_preimages (bd : E → Finset V) (Z : Finset V)
    (W : Finset (Finset E)) (H : Finset E) (slot : E → I) (U : Finset I) (l D : ℕ)
    (host : ∀ P ∈ W, P ⊆ H) (slots : ∀ P ∈ W, P.image slot ⊆ U)
    (uniq : ∀ P ∈ W, Set.InjOn slot P)
    (lost : ∀ P ∈ W, (P \ avoids bd Z P).card = l)
    (cap : ∀ i ∈ U, (H.filter (fun e => slot e = i)).card ≤ D) (P₀ : Finset E) :
    (W.filter (fun P => avoids bd Z P = P₀)).card ≤ U.card.choose l * D^l := by
  classical
  let F := W.filter (fun P => avoids bd Z P = P₀)
  let A := F.image (fun P => P \ P₀)
  have hfix (P) (hp : P ∈ F) : P₀ ⊆ P := (Finset.mem_filter.mp hp).2 ▸ Finset.filter_subset _ _
  have hinj : A.card = F.card := Finset.card_image_of_injOn (fun x hx y hy h =>
    by simpa only [Finset.sdiff_union_of_subset (hfix x hx), Finset.sdiff_union_of_subset (hfix y hy)]
       using congrArg (· ∪ P₀) h)
  change F.card ≤ _
  rw [← hinj]
  apply variable_slots_count A H slot U l D
  · intro T hT
    obtain ⟨P, hp, rfl⟩ := Finset.mem_image.mp hT
    exact Finset.sdiff_subset.trans (host P (Finset.mem_filter.mp hp).1)
  · intro T hT
    obtain ⟨P, hp, rfl⟩ := Finset.mem_image.mp hT
    exact (Finset.image_mono slot Finset.sdiff_subset).trans (slots P (Finset.mem_filter.mp hp).1)
  · intro T hT
    obtain ⟨P, hp, rfl⟩ := Finset.mem_image.mp hT
    exact (uniq P (Finset.mem_filter.mp hp).1).mono (fun _ ht => (Finset.mem_sdiff.mp ht).1)
  · intro T hT
    obtain ⟨P, hp, rfl⟩ := Finset.mem_image.mp hT
    rw [← (Finset.mem_filter.mp hp).2]
    exact lost P (Finset.mem_filter.mp hp).1
  · exact cap

private theorem choose_fiber {α β : Type*} [DecidableEq β] (F : Finset α) (hne : F.Nonempty)
    (key : α → β) (K : Finset β) (maps : ∀ P ∈ F, key P ∈ K) :
    ∃ k ∈ K, (F.filter (fun P => key P = k)).Nonempty ∧
      F.card ≤ K.card * (F.filter (fun P => key P = k)).card := by
  classical
  let mass (k : β) := (F.filter (fun P => key P = k)).card
  obtain ⟨k,hk,hmax⟩ := (F.image key).exists_max_image mass (hne.image _)
  obtain ⟨P,hP,hPk⟩ := Finset.mem_image.mp hk
  refine ⟨_,hPk ▸ maps P hP, ⟨_,Finset.mem_filter.mpr ⟨hP,hPk⟩⟩, ?_⟩
  rw [Nat.mul_comm]
  exact (Finset.card_le_mul_card_image F (mass k) hmax).trans
    (Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.image_subset_iff.mpr maps)))
/-- Trim forbidden vertices and pigeonhole size and coverage. The four factors
count loss sizes, covered sets, lost-slot choices and possible symbols.
The estimate includes empty words. -/
theorem exists_initial_family (bd : E → Finset V) (Z vertices : Finset V) (W : Finset (Finset E))
    (hne : W.Nonempty) (H : Finset E) (slot : E → I) (U : Finset I) (m d D : ℕ)
    (host : ∀ P ∈ W, P ⊆ H) (slots : ∀ P ∈ W, P.image slot ⊆ U)
    (uniq : ∀ P ∈ W, Set.InjOn slot P) (size : ∀ P ∈ W, P.card = m)
    (pack : ∀ P ∈ W, Matching bd P) (hd : ∀ t ∈ H, (bd t).card = d)
    (inside : ∀ t ∈ H, bd t ⊆ vertices) (cap : ∀ i ∈ U, (H.filter (fun e => slot e = i)).card ≤ D) :
    ∃ l ≤ Z.card, ∃ J ⊆ vertices, ∃ A : Finset (Finset E), A.Nonempty ∧ Disjoint J Z ∧
      J.card = (m-l)*d ∧
      (∀ P ∈ A, (∃ T ∈ W, avoids bd Z T = P) ∧ Matching bd P ∧ P.card = m-l ∧ covered bd P = J) ∧
      W.card ≤ (Z.card+1) * (vertices.card.choose J.card) * (U.card.choose l * D^l) * A.card := by
  classical
  let keep := avoids bd Z
  let num (T : Finset E) := (T \ keep T).card
  obtain ⟨l, hl, hn, h₁⟩ := choose_fiber W hne num (Finset.range (Z.card+1)) (fun T ht =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (erased_le_forbidden bd Z T (pack T ht))))
  let B := W.filter (fun T => num T = l)
  let C := B.image keep
  have h₂ : B.card ≤ (U.card.choose l * D^l) * C.card := by
    apply Finset.card_le_mul_card_image B
    exact fun P _ => forbidden_preimages bd Z B H slot U l D (fun T ht => host T (Finset.mem_filter.mp ht).1)
      (fun T ht => slots T (Finset.mem_filter.mp ht).1) (fun T ht => uniq T (Finset.mem_filter.mp ht).1)
      (fun _ ht => (Finset.mem_filter.mp ht).2) cap P
  have data (P) (hp : P ∈ C) : (∃ T ∈ W, keep T = P) ∧ Matching bd P ∧ P.card = m-l ∧
      covered bd P ⊆ vertices ∧ (covered bd P).card = (m-l)*d ∧ Disjoint (covered bd P) Z := by
    obtain ⟨T,ht,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨htW, heq⟩ := Finset.mem_filter.mp ht
    have hsub : keep T ⊆ T := Finset.filter_subset _ _
    have hm := matching_subset bd (pack T htW) hsub
    have hsize : (keep T).card = m-l := by
      have h := Finset.card_sdiff_add_card_eq_card hsub
      change (T \ keep T).card = l at heq
      rw [heq, size T htW] at h
      omega
    refine ⟨⟨T,htW,rfl⟩, hm, hsize, ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨t,ht,hv⟩ := (mem_covered bd).mp hv
      exact inside t (host T htW (hsub ht)) hv
    · rw [card_covered_matching bd hm (fun t ht => hd _ (host T htW (hsub ht))), hsize]
    · apply Finset.disjoint_left.mpr
      intro v hv hz
      obtain ⟨t,ht,hv⟩ := (mem_covered bd).mp hv
      exact Finset.disjoint_left.mp (Finset.mem_filter.mp ht).2 hv hz
  obtain ⟨J, hJ, hnA, h₃⟩ := choose_fiber C (hn.image _) (covered bd)
    (vertices.powersetCard ((m-l)*d)) (fun P hp => Finset.mem_powersetCard.mpr
      ⟨(data P hp).2.2.2.1,(data P hp).2.2.2.2.1⟩)
  let A := C.filter (fun P => covered bd P = J)
  obtain ⟨P₀,hP₀⟩ := hnA
  have h₀ := Finset.mem_filter.mp hP₀
  obtain ⟨hJsub,hJcard⟩ := Finset.mem_powersetCard.mp hJ
  refine ⟨l, Nat.le_of_lt_succ (Finset.mem_range.mp hl), J,hJsub,A,⟨P₀,hP₀⟩,
    h₀.2 ▸ (data P₀ h₀.1).2.2.2.2.2, hJcard, ?_, ?_⟩
  · intro P hp
    obtain ⟨hPC,hPJ⟩ := Finset.mem_filter.mp hp
    obtain ⟨hT, hm, hs, _⟩ := data P hPC
    exact ⟨hT,hm,hs,hPJ⟩
  · rw [Finset.card_range] at h₁
    rw [Finset.card_powersetCard, ← hJcard] at h₃
    calc
      W.card ≤ (Z.card+1)*((U.card.choose l * D^l)*(vertices.card.choose J.card*A.card)) :=
        h₁.trans (Nat.mul_le_mul_left _ (h₂.trans (Nat.mul_le_mul_left _ h₃)))
      _ = _ := by ac_rfl

end DesignThresholds.Shared
