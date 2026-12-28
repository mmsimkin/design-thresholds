module

public import DesignThresholds.BulkNibble
public import DesignThresholds.Basic

@[expose] public section

/-! Decode an exact labelled packing into the physical multidemands of §2. -/
noncomputable section
open Classical
namespace DesignThresholds.Bulk
open Shared
variable {F E C I : Type*} [DecidableEq F] [DecidableEq E] [DecidableEq C] [DecidableEq I]

omit [DecidableEq F] in
private theorem fiber_union {C : Type*} [DecidableEq C] {S T : Finset C} (dis : Disjoint S T)
    (p : C → Prop) [DecidablePred p] :
    ((S ∪ T).filter p).card = (S.filter p).card + (T.filter p).card := by
  rw [Finset.filter_union,Finset.card_union_of_disjoint (dis.mono (Finset.filter_subset ..) (Finset.filter_subset ..))]

omit [DecidableEq C] in
private theorem fiber_indicator {S : Finset C} {face : C → F} (inj : Set.InjOn face (S : Set C)) (e : F) :
    (S.filter (fun x => face x=e)).card = if e ∈ S.image face then 1 else 0 := by
  classical
  split_ifs with hit
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hit
    apply Finset.card_eq_one.mpr
    refine ⟨x,?_⟩
    ext y
    simp only [Finset.mem_filter,Finset.mem_singleton]
    exact ⟨fun h => inj h.1 hx h.2,fun eq => eq.symm ▸ ⟨hx,rfl⟩⟩
  · apply Finset.card_eq_zero.mpr
    exact Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
      hit (Finset.mem_image.mpr ⟨x,(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2⟩)

omit [DecidableEq I] in
/-- Counting matching edges through a physical face amounts to counting its
covered copies. Both per-edge and per-family physical injectivity are explicit. -/
theorem matching_fiber (bd : E → Finset F) (block : I → E) (edge : I → Finset C) (face : C → F)
    (M : Finset I) (matchM : Matching edge M) (unique : Set.InjOn block (M : Set I))
    (physical : ∀ t ∈ M, (edge t).image face = bd (block t))
    (inj : ∀ t ∈ M, Set.InjOn face (edge t : Set C)) (e : F) :
    (hits bd (M.image block) e).card = ((covered edge M).filter (fun x => face x=e)).card := by
  classical
  have image : hits bd (M.image block) e = (M.filter (fun t => e ∈ bd (block t))).image block := by
    ext b
    simp only [hits,Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨i,hi,rfl⟩,ee⟩; exact ⟨i,⟨hi,ee⟩,rfl⟩
    · rintro ⟨i,⟨hi,ee⟩,rfl⟩; exact ⟨⟨i,hi,rfl⟩,ee⟩
  rw [image,Finset.card_image_of_injOn (unique.mono (Finset.filter_subset ..)),Finset.card_filter,
    covered,Finset.filter_biUnion,Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro t ht
    rw [fiber_indicator (inj t ht),physical t ht]
  · intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    exact ne (matchM hi hj (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx').1)

omit [DecidableEq I] in
/-- Translate the two disjoint matchings into distinct physical blocks.
At every face the number of blocks plus its leftover indicator is the
original ordinary-copy count plus its designated reserve indicator. -/
theorem decode (bd : E → Finset F) (face : C → F) (U V : Finset C) (dis : Disjoint U V)
    (reserve_unique : Set.InjOn face (V : Set C)) (P : Finset I) (M : Finset E)
    (repairBlock : I → E) (repairEdge : I → Finset C) (auxEdge : E → Finset C)
    (p_unique : Set.InjOn repairBlock (P : Set I))
    (p_phys : ∀ i ∈ P, (repairEdge i).image face = bd (repairBlock i))
    (p_inj : ∀ i ∈ P, Set.InjOn face (repairEdge i : Set C))
    (m_phys : ∀ t ∈ M, (auxEdge t).image face = bd t)
    (m_inj : ∀ t ∈ M, Set.InjOn face (auxEdge t : Set C))
    (p_match : Matching repairEdge P) (m_match : Matching auxEdge M)
    (sep : Disjoint (P.image repairBlock) M)
    (p_subset : covered repairEdge P ⊆ U) (m_subset : covered auxEdge M ⊆ U ∪ V)
    (ufull : U \ covered repairEdge P ⊆ covered auxEdge M)
    (unused : Disjoint (covered auxEdge M) (covered repairEdge P)) :
    ∃ leftover ⊆ V.image face, ∀ e,
    (hits bd (P.image repairBlock ∪ M) e).card + (if e ∈ leftover then 1 else 0) =
      (U.filter (fun c => face c=e)).card + (if e ∈ V.image face then 1 else 0) := by
  classical
  let used := covered repairEdge P ∪ covered auxEdge M
  let rest := V \ used
  have full : used ∪ rest = U ∪ V := by
    ext x
    simp only [used,rest,Finset.mem_union,Finset.mem_sdiff]
    constructor
    · rintro ((hu | hm) | ⟨hv,_⟩)
      · exact Or.inl (p_subset hu)
      · exact Finset.mem_union.mp (m_subset hm)
      · exact Or.inr hv
    · rintro (hu | hv)
      · by_cases hp : x ∈ covered repairEdge P
        · exact Or.inl (Or.inl hp)
        · exact Or.inl (Or.inr (ufull (Finset.mem_sdiff.mpr ⟨hu,hp⟩)))
      · by_cases h : x ∈ used
        · exact Or.inl (Finset.mem_union.mp h)
        · exact Or.inr ⟨hv,fun hx => h (Finset.mem_union.mpr hx)⟩
  have apart : Disjoint used rest := Finset.disjoint_left.mpr (fun _ hi hj => (Finset.mem_sdiff.mp hj).2 hi)
  refine ⟨rest.image face,Finset.image_subset_image Finset.sdiff_subset,?_⟩
  intro e
  have hp := matching_fiber bd repairBlock repairEdge face P p_match p_unique p_phys p_inj e
  have hm := matching_fiber bd id auxEdge face M m_match (fun _ _ _ _ => id) m_phys m_inj e
  simp only [Finset.image_id] at hm
  have eq := congrArg (fun S : Finset C => (S.filter (fun x => face x=e)).card) full
  change ((used ∪ rest).filter _).card = ((U ∪ V).filter _).card at eq
  rw [fiber_union apart,fiber_union dis,fiber_indicator (reserve_unique.mono Finset.sdiff_subset),fiber_indicator reserve_unique] at eq
  rw [show used = _ ∪ _ from rfl,fiber_union unused.symm] at eq
  change ((P.image repairBlock ∪ M).filter _).card + _ = _
  rw [← hp,← hm] at eq
  rw [fiber_union sep]
  exact eq

/-- Exceptional demand copies to repair individually. -/
def repairTasks (U : Finset C) (face : C → F) (bad : Finset F) := U.filter (fun x => face x ∈ bad)

/-- Exact finite events used after sampling, with one auxiliary edge per
physical block. The real-valued margins govern post-repair applicability. -/
structure Ready (bd : E → Finset F) (face : C → F) (pick : F → C) (edge : E → Finset C)
    (U V : Finset C) (bad : Finset F) (S main ord res : Finset E)
    (d b k lam : ℕ) (D ξ : ℝ) : Prop where
  split : Disjoint U V
  designated : Set.InjOn face (V : Set C)
  base : ∀ f, face (pick f) = f
  positive_sides : ∀ t ∈ main, ∀ f ∈ bd t, pick f ∈ U
  main_sample : main ⊆ S
  aux_sample : ord ∪ res ⊆ S
  no_repeat : Disjoint main (ord ∪ res)
  categorical : Disjoint ord res
  width : ∀ t ∈ main, (bd t).card = d
  uniform : ∀ t ∈ ord ∪ res, (edge t).card = d
  physical : ∀ t ∈ ord ∪ res, (edge t).image face = bd t
  faithful : ∀ t ∈ ord ∪ res, Set.InjOn face (edge t : Set C)
  ordinary : ∀ t ∈ ord, edge t ⊆ U
  reserve : ∀ t ∈ res, edge t ⊆ U ∪ V ∧ ((edge t) ∩ U).card = 1
  multiplicity : ∀ f, (U.filter (fun x => face x = f)).card ≤ lam
  local_exceptions : ∀ e, (bad.filter (fun f => NearTwo bd S e f)).card ≤ k
  codegree : ∀ e f, e ≠ f → (S.filter (fun t => e ∈ bd t ∧ f ∈ bd t)).card ≤ b
  available : ∀ x ∈ repairTasks U face bad, (k+k*lam*d)*b < (hits bd main (face x)).card
  repair_budget : ((k+k*lam*d)*b:ℕ) ≤ D^(3/4:ℝ)/4
  codegree_budget : (b:ℝ) ≤ D^(3/4:ℝ)
  regular : ∀ x ∈ U, face x ∉ bad →
    D-3*D^(3/4:ℝ)/4 ≤ (hits edge ord x).card ∧ ((hits edge ord x).card:ℝ) ≤ D ∧
      D^(1-ξ) ≤ (hits edge res x).card
  reserve_cap : ∀ x ∈ V, ((hits edge res x).card:ℝ) ≤ D

/-- From the DP matching theorem and the finite sampling events, construct
one packing of distinct physical blocks. Its only missing demands are the
designated single copies of a subset of the reserve. -/
theorem repair_and_pack (external : DP28) (d : ℕ) (hd : 2 ≤ d) :
    ∃ N : ℕ, ∃ ξ : ℝ, 0 < ξ ∧ ξ < 1/4 ∧ ∀ D : ℝ, (N:ℝ) ≤ D →
    ∀ (F E C : Type) [DecidableEq F] [DecidableEq E] [DecidableEq C]
      (bd : E → Finset F) (face : C → F) (pick : F → C) (edge : E → Finset C)
      (U V : Finset C) (bad : Finset F) (S main ord res : Finset E) (b k lam : ℕ),
    Ready bd face pick edge U V bad S main ord res d b k lam D ξ →
    ∃ packing ⊆ main ∪ (ord ∪ res), ∃ leftover ⊆ V.image face, ∀ f,
      (hits bd packing f).card + (if f ∈ leftover then 1 else 0) =
        (U.filter (fun x => face x=f)).card + (if f ∈ V.image face then 1 else 0) := by
  classical
  obtain ⟨N,α,hα,_,run⟩ := reserveNibble_of_faithful external d hd
  let ξ := min α (1/8:ℝ)
  refine ⟨max 1 N,ξ,lt_min hα (by norm_num),(min_le_right ..).trans_lt (by norm_num),?_⟩
  intro D big F E C _ _ _ bd face pick edge U V bad S main ord res b k lam ready
  let tasks := repairTasks U face bad
  have one : 1 ≤ D := (show (1:ℝ) ≤ (max 1 N:ℕ) by exact_mod_cast le_max_left 1 N).trans big
  have hn : (N:ℝ) ≤ D := (Nat.cast_le.mpr (le_max_right ..)).trans big
  have tasksub : tasks ⊆ U := Finset.filter_subset ..
  have badtask (x) (hx : x ∈ tasks) := (Finset.mem_filter.mp hx).2
  have cap (f) : (tasks.filter (fun x => face x = f)).card ≤ lam :=
    (Finset.card_le_card (Finset.filter_subset_filter _ tasksub)).trans (ready.multiplicity f)
  have cd (A : Finset E) (sub : A ⊆ S) (f g) (ne : f ≠ g) :
      (A.filter (fun t => f ∈ bd t ∧ g ∈ bd t)).card ≤ b :=
    (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans (ready.codegree f g ne)
  obtain ⟨R,rep⟩ := exists_repair bd face S main ready.main_sample bad tasks badtask cap
    (fun t ht => ⟨hd.trans_eq (ready.width t ht).symm,(ready.width t ht).le⟩) ready.local_exceptions
    (cd main ready.main_sample) ready.available
  obtain ⟨pMatch,_,pSub,pEdges⟩ := repair_labels rep U pick ready.base ready.positive_sides tasksub badtask
  obtain ⟨M,sub,mMatch,coveredM,unused⟩ := matching_after_repair rep U V ready.split ready.main_sample
    ready.aux_sample ready.categorical badtask (fun _ hx h => Finset.mem_filter.mpr ⟨hx,h⟩)
    pick ready.base edge ready.physical ready.faithful ready.ordinary ready.reserve ready.uniform
    (fun t ht => (ready.width t ht).le) cap ready.local_exceptions ready.codegree ready.repair_budget
    ready.codegree_budget (D := D) (α := α) (fun x hx h => by
      obtain ⟨lo,hi,r⟩ := ready.regular x hx h
      exact ⟨lo,hi,(Real.rpow_le_rpow_of_exponent_le one (sub_le_sub_left (min_le_left ..) 1)).trans r⟩)
    ready.reserve_cap pSub (fun A B O T => run D hn E C A B O T edge)
  have mSub : covered edge M ⊆ U ∪ V := by
    intro x hx
    obtain ⟨t,ht,xt⟩ := Finset.mem_biUnion.mp hx
    rcases Finset.mem_union.mp (sub ht) with o | r
    · exact Finset.mem_union_left _ (ready.ordinary t o xt)
    · exact (ready.reserve t r).1 xt
  have pPhys : R.image Prod.snd ⊆ main := by
    intro t ht
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp ht
    exact (rep.blocks w hw).1
  obtain ⟨leftover,hL,counts⟩ := decode bd face U V ready.split ready.designated R M Prod.snd
    (repairEdge bd face pick) edge rep.physical_unique (fun w hw => (pEdges w hw).1)
    (fun w hw => (pEdges w hw).2) (fun t ht => ready.physical t (sub ht))
    (fun t ht => ready.faithful t (sub ht)) pMatch mMatch (ready.no_repeat.mono pPhys sub) pSub mSub coveredM unused
  exact ⟨_,Finset.union_subset_union pPhys sub,leftover,hL,counts⟩

/-- Ordinary demand copies, numbered below h_f=m_f-1_Y(f).
The designated reserve copy, if present, has the next unused number. -/
def demandCopies (G Y : Finset F) (m : F → ℕ) :=
  G.biUnion fun f => (Finset.range (m f - if f ∈ Y then 1 else 0)).image (fun i => (f,i))

def reserveCopies (Y : Finset F) (m : F → ℕ) :=
  Y.image (fun f => (f,m f - 1))

theorem demand_fiber (G Y : Finset F) (m : F → ℕ) {f : F} (hf : f ∈ G) :
    ((demandCopies G Y m).filter (fun c => c.1=f)).card = m f - if f ∈ Y then 1 else 0 := by
  classical
  have eq : (demandCopies G Y m).filter (fun c => c.1=f) =
      (Finset.range (m f-if f ∈ Y then 1 else 0)).image (fun i => (f,i)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx,old⟩ := Finset.mem_filter.mp hx
      obtain ⟨g,_,hg⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hg
      change g=f at old
      subst g
      exact Finset.mem_image.mpr ⟨i,hi,rfl⟩
    · intro hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨f,hf,Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩,rfl⟩
  rw [eq,Finset.card_image_of_injective _ (fun _ _ eq => congrArg Prod.snd eq),Finset.card_range]

theorem designated_faces (Y : Finset F) (m : F → ℕ) : (reserveCopies Y m).image Prod.fst = Y := by
  simp [reserveCopies,Finset.image_image,Function.comp_def]

theorem copies_disjoint (G Y : Finset F) (m : F → ℕ) :
    Disjoint (demandCopies G Y m) (reserveCopies Y m) := by
  apply Finset.disjoint_left.mpr
  intro x hu hv
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨g,_,hg⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp hg
  obtain rfl : g=f := congrArg Prod.fst eq
  obtain rfl : i = m g-1 := congrArg Prod.snd eq
  simp [hf] at hi

theorem designated_inj (Y : Finset F) (m : F → ℕ) :
    Set.InjOn Prod.fst (reserveCopies Y m : Set (F × ℕ)) := by
  rintro _ ha _ hb eq
  obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨g,_,rfl⟩ := Finset.mem_image.mp hb
  change f=g at eq
  rw [eq]

/-- Specialization to ordinary physical blocks. The bounded stochastic events
are those of Ready. Conditional on DP28, the only deficit in the resulting
ordinary physical face degrees is the single leftover copy on a subset of Y. -/
theorem ordinary_repair_and_pack (external : DP28) (q r : ℕ) (hr : 0 < r) (hrq : r < q) :
    ∃ N : ℕ, ∃ ξ : ℝ, 0 < ξ ∧ ξ < 1/4 ∧ ∀ D : ℝ, (N:ℝ) ≤ D →
    ∀ (n : ℕ) (m : Finset (Fin n) → ℕ) (Y : Finset (Finset (Fin n))), (∀ f ∈ Y, 0 < m f) →
    ∀ (bad S main ord res : Finset (Finset (Fin n)))
      (edge : Finset (Fin n) → Finset (Finset (Fin n) × ℕ)) (b k lam : ℕ),
    Ready (fun t => t.powersetCard r) Prod.fst (fun f => (f,0)) edge
      (demandCopies (ordinary n r) Y m) (reserveCopies Y m) bad S main ord res (q.choose r) b k lam D ξ →
    ∃ packing ⊆ main ∪ (ord ∪ res), ∃ leftover ⊆ Y, ∀ f ∈ ordinary n r,
      degree packing f = m f - if f ∈ leftover then 1 else 0 := by
  classical
  have hd : 2 ≤ q.choose r := by
    cases q with
    | zero => omega
    | succ q =>
      cases r with
      | zero => omega
      | succ r =>
        rw [Nat.choose_succ_succ]
        have h := Nat.choose_pos (n := q) (k := r.succ) (by omega)
        have h' := Nat.choose_pos (n := q) (k := r) (by omega)
        omega
  obtain ⟨N,ξ,pos,small,run⟩ := repair_and_pack external _ hd
  refine ⟨N,ξ,pos,small,?_⟩
  intro D hD n m Y supported bad S main ord res edge b k lam ready
  obtain ⟨M,sub,L,hL,counts⟩ := run D hD _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ready
  rw [designated_faces] at hL
  refine ⟨M,sub,L,hL,?_⟩
  intro f hf
  have exactCounts := counts f
  rw [designated_faces,demand_fiber _ _ m hf] at exactCounts
  have eq : hits (fun t : Finset (Fin n) => t.powersetCard r) M f =
      M.filter (fun t => f ⊆ t) := by ext t; simp [hits,Finset.mem_powersetCard,mem_ordinary.mp hf]
  rw [eq] at exactCounts
  change (M.filter (fun t => f ⊆ t)).card = _
  by_cases hy : f ∈ Y
  · have hp := supported f hy
    by_cases hl : f ∈ L <;> simp [hy,hl] at exactCounts ⊢ <;> omega
  · have hl : f ∉ L := fun h => hy (hL h)
    simpa [hy,hl] using exactCounts

end DesignThresholds.Bulk
