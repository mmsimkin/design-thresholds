module

public import DesignThresholds.Shared.InitialEntropy
public import DesignThresholds.Shared.UniformBranching
public import DesignThresholds.Shared.RestrictionProcess

@[expose] public section

/-! Starting entropy for Lemma 6, before Bernoulli retention. -/
noncomputable section
namespace DesignThresholds.Shared

variable {E V : Type*} [DecidableEq V] [DecidableEq E]

/-- Matchings with one common covered set avoiding the forbidden vertices,
encoded by their single incident edge at each occupied slot. -/
structure StartingFamily (bd : E → Finset V) (host : Finset E) (vertices U Z : Finset V)
    (d : ℕ) (D ε : ℝ) where
  input : Restriction.Input E V
  J : Finset V
  slots : input.slots ⊆ U
  inside : J ⊆ vertices
  avoid : Disjoint J Z
  host_edges : ∀ M ∈ input.original, M ⊆ host
  pack : ∀ M ∈ input.original, Matching bd M ∧ covered bd M = J
  uniform : J.card = input.slots.card*d
  capacity : ∀ i ∈ input.slots, ((input.pool i).card : ℝ) ≤ D
  large : (1-ε)*U.card ≤ (input.slots.card:ℝ)
  entropy : input.slots.card*Real.log D - ((d:ℝ)-1)*U.card - ε*U.card ≤ Real.log input.original.card

private theorem encode_start (bd : E → Finset V) (host : Finset E) (vertices U Z J : Finset V)
    (A : Finset (Finset E)) (slot : E → V) {d m : ℕ} {D ε : ℝ}
    (live : A.Nonempty) (inside : J ⊆ vertices) (avoid : Disjoint J Z) (size : J.card = m*d)
    (incl : ∀ M ∈ A, M ⊆ host)
    (words : ∀ M ∈ A, Matching bd M ∧ M.card = m ∧ covered bd M = J)
    (one : ∀ e ∈ host, bd e ∩ U = {slot e})
    (cap : ∀ i ∈ U, ((Greedy.through bd host i).card : ℝ) ≤ D)
    (large : (1-ε)*U.card ≤ (m:ℝ))
    (entropy : m*Real.log D - ((d:ℝ)-1)*U.card - ε*U.card ≤ Real.log A.card) :
    Nonempty (StartingFamily bd host vertices U Z d D ε) := by
  classical
  have inc (e : E) (he : e ∈ host) : slot e ∈ bd e ∧ slot e ∈ U :=
    Finset.mem_inter.mp ((one e he).symm ▸ Finset.mem_singleton_self (slot e))
  have unique (M : Finset E) (hm : M ∈ A) : Set.InjOn slot (M : Set E) := by
    intro e he f hf h
    exact (words M hm).1 he hf (inc e (incl M hm he)).1 (h ▸ (inc f (incl M hm hf)).1)
  have occ (M : Finset E) (hm : M ∈ A) : M.image slot = J ∩ U := by
    ext i
    rw [← (words M hm).2.2]
    constructor
    · intro hi
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hi
      have h := inc e (incl M hm he)
      exact Finset.mem_inter.mpr ⟨(mem_covered bd).mpr ⟨e,he,h.1⟩,h.2⟩
    · intro hi
      obtain ⟨hc,hu⟩ := Finset.mem_inter.mp hi
      obtain ⟨e,he,iv⟩ := (mem_covered bd).mp hc
      have a : i ∈ bd e ∩ U := Finset.mem_inter.mpr ⟨iv,hu⟩
      rw [one e (incl M hm he),Finset.mem_singleton] at a
      exact Finset.mem_image.mpr ⟨e,he,a.symm⟩
  let F : Restriction.Input E V := ⟨slot,J ∩ U,A,live,occ,unique⟩
  obtain ⟨M,hM⟩ := live
  have card : F.slots.card = m := by
    change (J ∩ U).card = m
    rw [← occ M hM, Finset.card_image_of_injOn (unique M hM),(words M hM).2.1]
  refine ⟨⟨F,J,Finset.inter_subset_right,inside,avoid,incl,fun M hm => ⟨(words M hm).1,(words M hm).2.2⟩,
    card ▸ size,?_,card ▸ large,card ▸ entropy⟩⟩
  intro i hi
  apply le_trans _ (cap i (Finset.mem_inter.mp hi).2)
  apply Nat.cast_le.mpr (Finset.card_le_card ?_)
  intro e he
  obtain ⟨hs,si⟩ := Finset.mem_filter.mp he
  obtain ⟨P,hp,hpe⟩ := Finset.mem_biUnion.mp hs
  exact Finset.mem_filter.mpr ⟨incl P hp hpe,si ▸ (inc e (incl P hp hpe)).1⟩

universe uE uV

/-- The starting entropy estimate of Lemma 6 on a near-regular slot host,
uniformly over the host and the forbidden set after choosing ε. -/
theorem uniform_starting_family (d : ℕ) (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∃ ω : ℝ, 0 < ω ∧ ∃ N₀ : ℕ, ∀ {E : Type uE} {V : Type uV} [DecidableEq E] [DecidableEq V]
      (bd : E → Finset V) (host : Finset E) (vertices U Z : Finset V) (D : ℝ) (c : ℕ),
      N₀ ≤ U.card → 0 < D → vertices.card ≤ d*U.card → U ⊆ vertices →
      (∀ e ∈ host, bd e ⊆ vertices) → (∀ e ∈ host, (bd e ∩ U).card = 1) →
      (∀ e ∈ host, (bd e).card = d) →
      (∀ x y, x ≠ y → (Greedy.through bd host x ∩ Greedy.through bd host y).card ≤ c) →
      c*Real.log U.card ≤ ω*D → (Z.card:ℝ) ≤ ω*U.card →
      (∀ v ∈ vertices, (1-ω)*D ≤ (Greedy.through bd host v).card ∧
        ((Greedy.through bd host v).card:ℝ) ≤ D) →
      Nonempty (StartingFamily bd host vertices U Z d D ε) := by
  classical
  obtain ⟨γ₀, hgpos, hghalf, n₁, trim⟩ := initial_entropy_from_paths.{uE,uV} d hd hε
  let γ := min γ₀ (ε/2)
  have hg : 0 < γ := lt_min hgpos (half_pos hε)
  have hgsmall : γ ≤ γ₀ := min_le_left _ _
  have heps : γ ≤ ε/2 := min_le_right _ _
  let a := Real.exp (-ε/6)
  have ha : 0 < a := Real.exp_pos _
  have ha1 : a < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  obtain ⟨τ, hτ, n₂, branch⟩ :=
    Greedy.uniform_branching.{uE,uV} d hd (half_pos hg) ha ha1
  obtain ⟨n₃,hn₃⟩ := exists_nat_ge (2/γ)
  let ω := min τ γ
  refine ⟨ω,lt_min hτ hg,max (max n₁ n₂) (max 1 n₃),?_⟩
  intro E V _ _ bd host vertices U Z D c large hD size slots inside oneSlot uniform codeg scale forbidden degrees
  have n1 := ((le_max_left n₁ n₂).trans (le_max_left _ _)).trans large
  have n2 := ((le_max_right n₁ n₂).trans (le_max_left _ _)).trans large
  have n3 := ((le_max_right 1 n₃).trans (le_max_right _ _)).trans large
  have Upos : 0 < U.card := ((le_max_left 1 n₃).trans (le_max_right _ _)).trans large
  have U₀ : 0 ≤ (U.card:ℝ) := Nat.cast_nonneg _
  have reach : 2 ≤ (U.card:ℝ)*γ := (div_le_iff₀ hg).mp (hn₃.trans (Nat.cast_le.mpr n3))
  let u := ⌊(1-γ/2)*U.card⌋₊
  have window : (u:ℝ) ≤ (1-γ/2)*U.card :=
    Nat.floor_le (mul_nonneg (by linarith only [hgsmall,hghalf]) U₀)
  have horizon : (1-γ)*U.card ≤ (u:ℝ) := by
    have floorBound := Nat.lt_floor_add_one ((1-γ/2)*U.card)
    change (1-γ/2)*U.card < (u:ℝ)+1 at floorBound
    linarith only [floorBound,reach]
  have capω : ω*D ≤ τ*D := mul_le_mul_of_nonneg_right (min_le_left _ _) hD.le
  have closeness (v : V) (hv : v ∈ vertices) : |((Greedy.through bd host v).card:ℝ)-D| ≤ τ*D := by
    obtain ⟨hlo,hhi⟩ := degrees v hv
    rw [abs_of_nonpos (sub_nonpos.mpr hhi)]
    linarith only [hlo,capω]
  have one (e : E) (he : e ∈ host) : (U.filter (· ∈ bd e)).card = 1 := by
    rw [show U.filter (· ∈ bd e) = bd e ∩ U by ext x; simp [and_comm],oneSlot e he]
  obtain ⟨paths,hpaths,lengths,choices,mass⟩ := branch bd host vertices U D c u n2 hD window
    size slots inside one uniform codeg (scale.trans capω) closeness
  let slot (e : E) := if he : e ∈ host then (Finset.card_eq_one.mp (oneSlot e he)).choose
    else (Finset.card_pos.mp Upos).choose
  have chosen (e : E) (he : e ∈ host) : bd e ∩ U = {slot e} := by
    simpa only [slot,dite_eq_left he] using (Finset.card_eq_one.mp (oneSlot e he)).choose_spec
  have incident (e : E) (he : e ∈ host) : slot e ∈ U ∧ slot e ∈ bd e := by
    have hx : slot e ∈ bd e ∩ U := (chosen e he).symm ▸ Finset.mem_singleton_self _
    exact (Finset.mem_inter.mp hx).symm
  have occupied (e : E) (he : e ∈ host) : (bd e).Nonempty := ⟨_,(incident e he).2⟩
  have cap (i : V) (hi : i ∈ U) : ((Greedy.through bd host i).card:ℝ) ≤ D :=
    (degrees i (slots hi)).2
  have capacity (i : V) (hi : i ∈ U) : ((host.filter (fun e => slot e = i)).card:ℝ) ≤ D := by
    apply le_trans _ (cap i hi)
    apply Nat.cast_le.mpr (Finset.card_le_card ?_)
    intro e he
    obtain ⟨he,hslot⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨he,hslot ▸ (incident e he).2⟩
  have leN : u ≤ U.card := Nat.cast_le (α := ℝ) |>.mp (by linarith only [window,mul_nonneg hg.le U₀])
  have Zsmall := forbidden.trans (mul_le_mul_of_nonneg_right (min_le_right τ γ) U₀)
  obtain ⟨m, _, J, A, htrim, hsize, hlarge, entropy⟩ :=
    trim bd Z vertices U host slot n1 leN hD hgsmall le_rfl size Zsmall horizon uniform inside incident
      capacity paths hpaths lengths choices mass
  apply encode_start bd host vertices U Z J A slot htrim.live htrim.inside htrim.disjoint hsize
    _ (fun P hP => (htrim.words P hP).2) chosen cap _ entropy
  · intro P hP
    obtain ⟨T,hT,rfl⟩ := (htrim.words P hP).1
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hT
    exact (Finset.filter_subset _ _).trans
      (Greedy.legal_matching bd (Greedy.legal_of_mem bd (hpaths hl)) occupied).1
  · exact (mul_le_mul_of_nonneg_right (by linarith only [heps] : 1-ε ≤ 1-2*γ) U₀).trans hlarge

end DesignThresholds.Shared
