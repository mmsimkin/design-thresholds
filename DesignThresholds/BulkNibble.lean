module

public import DesignThresholds.BulkLabelled
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! The external nibble with reserves and its finite repair interface (ordinary §2).
The edge index is the categorical physical block, even if labelled edges coincide. -/
noncomputable section
open Classical
namespace DesignThresholds.Bulk
open Shared
variable {F E C : Type*} [DecidableEq F] [DecidableEq E] [DecidableEq C]

/-- Specialization of Delcourt–Postle, Refined absorption, Theorem 2.8, to
β=1/4, G₁ on U and G₂ on U⊔V. This is an external input. The integer d is
the uniformity of the copy hypergraph, not the design face rank. -/
def NibbleAt (d : ℕ) (D α : ℝ) (E C : Type*) [DecidableEq E] [DecidableEq C] : Prop :=
  ∀ (U V : Finset C) (ord res : Finset E) (edge : E → Finset C),
    Disjoint U V → Disjoint ord res → (∀ t ∈ ord ∪ res, (edge t).card = d) →
    (∀ t ∈ ord, edge t ⊆ U) → (∀ t ∈ res, edge t ⊆ U ∪ V ∧ ((edge t) ∩ U).card = 1) →
    (∀ x ∈ U, D-D^(3/4:ℝ) ≤ (hits edge ord x).card ∧ ((hits edge ord x).card:ℝ) ≤ D) →
    (∀ x ∈ U, D^(1-α) ≤ (hits edge res x).card) → (∀ x ∈ V, ((hits edge res x).card:ℝ) ≤ D) →
    (∀ x y, x ≠ y → ((pairs edge (ord ∪ res) x y).card:ℝ) ≤ D^(3/4:ℝ)) →
    ∃ M ⊆ ord ∪ res, Matching edge M ∧ U ⊆ covered edge M

/-- Constants depend on uniformity and precede both finite vertex and edge types. -/
def ReserveNibbleInput (d : ℕ) : Prop :=
  ∃ N : ℕ, ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ D : ℝ, (N:ℝ) ≤ D →
    ∀ (E C : Type) [DecidableEq E] [DecidableEq C], NibbleAt d D α E C

/-- Real-exponent identity linking the degree convention in the external
theorem, D(1-D^(-β)), to the displayed bulk-packing lower bound. -/
theorem nibble_ordinary_threshold {D : ℝ} (pos : 0 < D) :
    D*(1-D^(-(1/4):ℝ)) = D-D^(3/4:ℝ) := by
  rw [mul_sub,mul_one,show D*D^(-(1/4):ℝ) = D^(1:ℝ)*D^(-(1/4):ℝ) by rw [Real.rpow_one],
    ← Real.rpow_add pos]; norm_num

/-- The upstream theorem's general interface, retaining both vertex sets,
all four degree tests, and labelled parallel edges. Its graph predicates
are expanded to finite-set conditions. -/
def DP28 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ β : ℝ, 0 < β → β < 1 → ∃ (D₀ : ℕ) (α : ℝ), 0 < α ∧ α < 1 ∧
    ∀ D : ℝ, (D₀:ℝ) ≤ D → ∀ (C E : Type) [DecidableEq C] [DecidableEq E]
    (edge : E → Finset C) (V₁ V₂ A B : Finset C) (O T : Finset E),
    (∀ e ∈ O ∪ T, (edge e).card = d) →
    (∀ x y, x ≠ y → ((pairs edge (O ∪ T) x y).card:ℝ) ≤ D^(1-β)) → Disjoint O T →
    (V₂ = A ∪ B ∧ (∀ e ∈ T, edge e ⊆ V₂) ∧ ∀ e ∈ T, ((edge e) ∩ A).card = 1) →
    (∀ x ∈ B, ((hits edge T x).card:ℝ) ≤ D) → (∀ x ∈ A, D^(1-α) ≤ (hits edge T x).card) →
    (∀ e ∈ O, edge e ⊆ V₁) → V₁ ∩ V₂ = A →
    (∀ x ∈ V₁, ((hits edge O x).card:ℝ) ≤ D) →
    (∀ x ∈ A, D*(1-D^(-β)) ≤ (hits edge O x).card) →
    ∃ M : Finset E, M ⊆ O ∪ T ∧ (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint (edge e) (edge f)) ∧
      ∀ x ∈ A, ∃ t ∈ M, x ∈ edge t

/-- Set β=1/4, V₁=A=U, V₂=U∪V, B=V in the full matching theorem.
The stronger reserve exponent can subsequently be decreased for D≥1. -/
theorem reserveNibble_of_faithful (external : DP28) (d : ℕ) (hd : 2 ≤ d) : ReserveNibbleInput d := by
  obtain ⟨N,α,hα,hα',run⟩ := external d hd (1/4) (by norm_num) (by norm_num)
  refine ⟨max N 1,α,hα,hα',?_⟩
  intro D big E C _ _ U V O T edge _dis sep size ord res ordinary reserve cap codeg
  have hn : (N:ℝ) ≤ D := (Nat.cast_le.mpr (le_max_left ..)).trans big
  have pos : 0 < D := lt_of_lt_of_le (Nat.cast_pos.mpr (show 0 < max N 1 by omega)) big
  obtain ⟨M,sub,matchM,cover⟩ := run D hn C E edge U (U ∪ V) U V O T size
    (by norm_num; exact codeg) sep ⟨rfl,fun t ht => (res t ht).1,fun t ht => (res t ht).2⟩
    cap reserve ord (Finset.inter_eq_left.mpr Finset.subset_union_left)
    (fun x hx => (ordinary x hx).2) (fun x hx => by rw [nibble_ordinary_threshold pos]; exact (ordinary x hx).1)
  exact ⟨M,sub,fun _ he _ hf _ hv hv' => Classical.byContradiction (fun h =>
    Finset.disjoint_left.mp (matchM _ he _ hf h) hv hv'),fun x hx => Finset.mem_biUnion.mpr (cover x hx)⟩

omit [DecidableEq E] [DecidableEq F] in
private theorem survivor_sub {edge : E → Finset C} {T : Finset E} {used : Finset C} :
    remaining edge T used ⊆ T := Finset.filter_subset ..

omit [DecidableEq E] in
/-- The labelled codegree bound follows from the physical codegree of the
two-sample union; different copies of a single face have codegree zero. -/
theorem labelled_codegree {bd : E → Finset F} {face : C → F} {edge : E → Finset C}
    {pool pool' : Finset E} (sub : pool' ⊆ pool) (physical : ∀ t ∈ pool', (edge t).image face = bd t)
    (inj : ∀ t ∈ pool', Set.InjOn face (edge t : Set C))
    {b : ℕ} (bound : ∀ e f, e ≠ f → (pool.filter (fun t => e ∈ bd t ∧ f ∈ bd t)).card ≤ b)
    {x y : C} (ne : x ≠ y) : (pairs edge pool' x y).card ≤ b := by
  classical
  by_cases eq : face x = face y
  · have none : pairs edge pool' x y = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun t ht => by
      obtain ⟨ht,hx,hy⟩ := Finset.mem_filter.mp ht
      exact ne (inj t ht hx hy eq)
    simp [none]
  · apply (Finset.card_le_card (t := pool.filter (fun t => face x ∈ bd t ∧ face y ∈ bd t)) _).trans (bound _ _ eq)
    intro t ht
    obtain ⟨ht,xt,yt⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨sub ht,physical t ht ▸ Finset.mem_image_of_mem face xt,
      physical t ht ▸ Finset.mem_image_of_mem face yt⟩

/-- A surviving copy has sufficiently high ordinary degree if the local
loss budget fits one quarter of D^(3/4). Reserve degree is preserved exactly.
Codegrees are measured on the full physical sample S. -/
theorem matching_after_repair {bd : E → Finset F} {face : C → F} {bad : Finset F} {S main ord res : Finset E}
    {tasks : Finset C} {R : Finset (C × E)} (repair : Repair bd face bad main tasks R)
    (U V : Finset C) (demand : Disjoint U V) (sample : main ⊆ S) (auxsample : ord ∪ res ⊆ S)
    (sep : Disjoint ord res) (badtask : ∀ x ∈ tasks, face x ∈ bad)
    (spent : ∀ x ∈ U, face x ∈ bad → x ∈ tasks)
    (pick : F → C) (base : ∀ f, face (pick f) = f) (edge : E → Finset C)
    (physical : ∀ t ∈ ord ∪ res, (edge t).image face = bd t) (inj : ∀ t ∈ ord ∪ res, Set.InjOn face (edge t : Set C))
    (ordOnly : ∀ t ∈ ord, edge t ⊆ U) (resOnly : ∀ t ∈ res, edge t ⊆ U ∪ V ∧ ((edge t) ∩ U).card = 1)
    {b k d lam : ℕ} (uniform : ∀ t ∈ ord ∪ res, (edge t).card = d) (width : ∀ t ∈ main, (bd t).card ≤ d)
    (cap : ∀ e, (tasks.filter (fun y => face y=e)).card ≤ lam)
    (ball : ∀ e, (bad.filter (fun f => NearTwo bd S e f)).card ≤ k)
    (codeg : ∀ e f, e ≠ f → (S.filter (fun t => e ∈ bd t ∧ f ∈ bd t)).card ≤ b)
    {D α : ℝ} (small : ((k+k*lam*d)*b:ℕ) ≤ D^(3/4:ℝ)/4) (cb : (b:ℝ) ≤ D^(3/4:ℝ))
    (reg : ∀ x ∈ U, face x ∉ bad →
      D-3*D^(3/4:ℝ)/4 ≤ (hits edge ord x).card ∧ ((hits edge ord x).card:ℝ) ≤ D ∧
      D^(1-α) ≤ (hits edge res x).card) (rmax : ∀ x ∈ V, ((hits edge res x).card:ℝ) ≤ D)
    (usedU : covered (repairEdge bd face pick) R ⊆ U)
    (nibble : ∀ (A B : Finset C) (O T : Finset E), Disjoint A B → Disjoint O T →
      (∀ t ∈ O ∪ T, (edge t).card = d) → (∀ t ∈ O, edge t ⊆ A) →
      (∀ t ∈ T, edge t ⊆ A ∪ B ∧ ((edge t) ∩ A).card = 1) →
      (∀ x ∈ A, D-D^(3/4:ℝ) ≤ (hits edge O x).card ∧ ((hits edge O x).card:ℝ) ≤ D) →
      (∀ x ∈ A, D^(1-α) ≤ (hits edge T x).card) → (∀ x ∈ B, ((hits edge T x).card:ℝ) ≤ D) →
      (∀ x y, x ≠ y → ((pairs edge (O ∪ T) x y).card:ℝ) ≤ D^(3/4:ℝ)) →
      ∃ M ⊆ O ∪ T, Matching edge M ∧ A ⊆ covered edge M) :
    let used := covered (repairEdge bd face pick) R
    ∃ M ⊆ ord ∪ res, Matching edge M ∧ U \ used ⊆ covered edge M ∧ Disjoint (covered edge M) used := by
  classical
  let used := covered (repairEdge bd face pick) R
  let O := remaining edge ord used
  let T := remaining edge res used
  have inside : O ∪ T ⊆ ord ∪ res := Finset.union_subset_union survivor_sub survivor_sub
  have good (x) (hx : x ∈ U \ used) : face x ∉ bad := by
    intro h
    obtain ⟨w,hw,eq⟩ := Finset.mem_image.mp (repair.processed.symm ▸ spent x (Finset.mem_sdiff.mp hx).1 h)
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr ⟨w,hw,eq ▸ Finset.mem_insert_self ..⟩)
  have nonhit (t) (ht : t ∈ O ∪ T) : Disjoint (edge t) used :=
    (Finset.mem_union.mp ht).elim (fun h => (Finset.mem_filter.mp h).2) (fun h => (Finset.mem_filter.mp h).2)
  have degmon (A : Finset E) (x : C) :
      (hits edge (remaining edge A used) x).card ≤ (hits edge A x).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ survivor_sub)
  have ordsub : ord ⊆ S := Finset.subset_union_left.trans auxsample
  have ordcode (e f) (ne : e ≠ f) : (ord.filter (fun t => e ∈ bd t ∧ f ∈ bd t)).card ≤ b :=
    (Finset.card_le_card (Finset.filter_subset_filter _ ordsub)).trans (codeg e f ne)
  obtain ⟨M,subM,matchM,cov⟩ := nibble (U \ used) V O T (demand.mono_left Finset.sdiff_subset)
    (sep.mono survivor_sub survivor_sub) (fun _ ht => uniform _ (inside ht)) (by
      intro t ht x hx
      exact Finset.mem_sdiff.mpr ⟨ordOnly t (survivor_sub ht) hx,Finset.disjoint_left.mp
        (nonhit t (Finset.mem_union_left _ ht)) hx⟩) (by
      intro t ht
      have ⟨sub,one⟩ := resOnly t (survivor_sub ht)
      have dis := nonhit t (Finset.mem_union_right _ ht)
      refine ⟨fun x hx => ?_,?_⟩
      · rcases Finset.mem_union.mp (sub hx) with hu | hv
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu,Finset.disjoint_left.mp dis hx⟩)
        · exact Finset.mem_union_right _ hv
      · have eq : edge t ∩ (U \ used) = edge t ∩ U := by
          ext x; simp only [Finset.mem_inter,Finset.mem_sdiff]; constructor
          · rintro ⟨h,h',_⟩; exact ⟨h,h'⟩
          · rintro ⟨h,h'⟩; exact ⟨h,h',Finset.disjoint_left.mp dis h⟩
        rwa [eq]) (by
      intro x hx
      obtain ⟨lo,hi,_⟩ := reg x (Finset.mem_sdiff.mp hx).1 (good x hx)
      have lost := remaining_ordinary repair sample ordsub badtask pick base width cap ball edge
        (fun _ h => physical _ (Finset.mem_union_left _ h)) (fun _ h => inj _ (Finset.mem_union_left _ h))
        ordcode x (Finset.mem_sdiff.mp hx).2
      change (hits edge ord x).card ≤ (hits edge O x).card + _ at lost
      have loss' := (Nat.cast_le (α := ℝ)).mpr lost
      rw [Nat.cast_add] at loss'
      exact ⟨by linarith only [lo,small,loss'],(Nat.cast_le.mpr (degmon ord x)).trans hi⟩) (by
      intro x hx
      rw [show hits edge T x = hits edge res x from remaining_reserve usedU (fun _ ht => (resOnly _ ht).2) hx]
      exact (reg x (Finset.mem_sdiff.mp hx).1 (good x hx)).2.2)
    (fun x hx => (Nat.cast_le.mpr (degmon res x)).trans (rmax x hx)) (by
      intro x y ne
      apply le_trans _ cb
      exact_mod_cast labelled_codegree (inside.trans auxsample) (fun _ h => physical _ (inside h))
        (fun _ h => inj _ (inside h)) codeg ne)
  refine ⟨M,subM.trans inside,matchM,cov,Finset.disjoint_left.mpr ?_⟩
  intro x hx
  obtain ⟨t,ht,xt⟩ := Finset.mem_biUnion.mp hx
  exact Finset.disjoint_left.mp (nonhit t (subM ht)) xt

end DesignThresholds.Bulk
