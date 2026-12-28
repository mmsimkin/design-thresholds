module

public import DesignThresholds.LowHistory

@[expose] public section

/-! A repair fixed on a revealed low-star history simultaneously works
for all compatible core samples and all later physical prefixes. -/
noncomputable section
namespace DesignThresholds.Process.Arrival
open Finset Bulk Bulk.Product Filter
open scoped Classical Topology
variable {V : Type} [DecidableEq V] {Q F L : Finset (Finset V)} {r n lam t : ℕ} {y : Q→Mark}

def earlyFlag (z : Mark) : Bool := decide (z.2.2=.early)
def arrivalBand (z : Mark) := z.2.2.index

theorem GoodHistory.observed_degree (h : GoodHistory Q F L r n lam t y) (shape : ∀e∈F,e.card=r)
    {e} (ef : e∈F) (off : e∉L) : degree (flags (L.biUnion (star Q)) y Prod.fst) e≤1 := by
  let H := L.biUnion (star Q)
  let S := (observed Q H).filter (fun i=>(y i).1=true)
  have facts (i) (hi : i∈S) : i∈visibleLate Q L y ∧ ∃f∈F,f∈L ∧ f∈blockFaces Q r i := by
    obtain ⟨seen,bit⟩ := mem_filter.mp hi
    have ih : i.val∈H := (mem_filter.mp seen).2
    obtain ⟨f,hf,fi⟩ := mem_biUnion.mp ih
    exact ⟨mem_filter.mpr ⟨seen,by rw [h.earlyCore i ih bit];decide⟩,f,h.low hf,hf,
      mem_powersetCard.mpr ⟨(mem_filter.mp fi).2,shape f (h.low hf)⟩⟩
  rw [show flags H y Prod.fst=S.map (Function.Embedding.subtype _) by rfl,
    LowRepair.projected_degree S (shape e ef)]
  apply card_le_one.mpr;intro i hi j hj
  have a := facts i (mem_inter.mp hi).1
  have b := facts j (mem_inter.mp hj).1
  exact distinct_sides (blockFaces Q r) F (visibleLate Q L y) (·∈L) h.noPath h.noOverlap off a.1 b.1
    (mem_filter.mp (mem_inter.mp hi).2).2 (mem_filter.mp (mem_inter.mp hj).2).2 a.2 b.2

theorem GoodHistory.config_degrees (h : GoodHistory Q F L r n lam t y) (shape : ∀e∈F,e.card=r)
    (R : LowRepair Q F L lam) (C : Finset (Finset V))
    (inside : C∈configs (Q\L.biUnion (star Q)) (F\L) (star Q) (need Q L t y)) :
    ∀e∈F,0<R.residual e → t-1≤degree C e := by
  obtain ⟨sub,large⟩ := mem_filter.mp inside
  intro e ef pos
  have off : e∉L := fun he=>by rw [R.zero he] at pos;omega
  have grow := large e (mem_sdiff.mpr ⟨ef,off⟩)
  rw [need,degree_star_inter ((mem_powerset.mp sub).trans sdiff_subset)] at grow
  have cost := h.observed_degree shape ef off
  omega

theorem half_threshold {b : ℝ} (bp : 0<b) : ∀ᶠ n : ℕ in atTop,
    (b/2)*Real.log n ≤ ((⌈b*Real.log n⌉₊-1:ℕ):ℝ) := by
  have l := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [l.eventually_ge_atTop (2/b)] with n big
  have two := (div_le_iff₀ bp).mp big
  change 2≤Real.log n*b at two
  have ceiling := Nat.le_ceil (b*Real.log n)
  have non : 1≤⌈b*Real.log n⌉₊ := by
    by_contra! lt
    have zero : ⌈b*Real.log n⌉₊=0 := by omega
    rw [zero,Nat.cast_zero] at ceiling
    linarith only [ceiling,two]
  rw [Nat.cast_sub non,Nat.cast_one]
  linarith only [two,ceiling]

theorem early_prefix (Q : Finset (Finset V)) (priority : Q≃Fin Q.card) (x : Q→Mark) :
    let S := univ.filter (fun i : Q=>(x i).2.2=.early)
    initial Q (order priority arrivalBand x) S.card=flags Q x earlyFlag := by
  intro S
  have first : ∀i∈S,∀j,j∉S → order priority arrivalBand x i<order priority arrivalBand x j := by
    intro i hi j hj
    have a := (mem_filter.mp hi).2
    have b : (x j).2.2≠.early := fun eq=>hj (mem_filter.mpr ⟨mem_univ _,eq⟩)
    apply (order_lt ..).mpr (Or.inl ?_)
    change (x i).2.2.index<(x j).2.2.index
    rw [a]
    cases z : (x j).2.2 <;> simp_all [Band.index]
  rw [initial_of_ranked Q _ S first]
  simp [S,earlyFlag,flags,observed]

/-- Choose one repair before looking at free bits. Every block on a
disclosed star is available as a dummy in the conditional remainder. -/
theorem GoodHistory.repair (h : GoodHistory Q F L r n lam t y) (shape : ∀e∈F,e.card=r)
    (lp : 1≤lam) (priority : Q≃Fin Q.card) :
    ∃ R : LowRepair Q F L lam,∀x : Q→Mark,pinned (L.biUnion (star Q)) y x →
      (∀i : Q, (x i).1=true ∨ (x i).2.1=true → (x i).2.2=.early) →
      (¬∀e∈F,lam≤degree (flags Q x earlyFlag) e) →
      Robust.Decomposes F ∅ R.residual ((flags (Q\L.biUnion (star Q)) x Prod.fst∪
        flags (Q\L.biUnion (star Q)) x (fun z=>z.2.1))∪L.biUnion (star Q)) →
      Good Q F lam (order priority arrivalBand x) := by
  obtain ⟨R,_,all⟩ := LowRepair.build_bands Q F L r lam shape h.low priority arrivalBand y 1
    (visibleLate Q L y) (by
      intro e he i hi
      have scope := low_star_scope he hi
      simp only [visibleLate,observed,mem_filter,mem_univ,true_and,scope,arrivalBand]
      cases (y i).2.2 <;> decide) h.enoughLate h.noPath h.noOverlap
  refine ⟨R,?_⟩
  intro x fixed legal early solution k _ ready
  have agreement := all x (fun e he i hi=>by rw [fixed i (low_star_scope he hi)]) k (fun e he=>ready e (h.low he))
  let S := univ.filter (fun i : Q=>(x i).2.2=.early)
  let π := order priority arrivalBand x
  have init : initial Q π S.card=flags Q x earlyFlag := early_prefix Q priority x
  have room : S.card≤k := by
    by_contra! tooLate
    apply early;intro e ef
    rw [←init]
    exact (ready e ef).trans (degree_mono (initial_mono Q π tooLate.le) _)
  have incl : flags Q x earlyFlag⊆initial Q π k := init ▸ initial_mono Q π room
  apply R.finish lp _ _ agreement _ solution
  intro B hb outside
  rcases mem_union.mp hb with free|old
  · exfalso;apply outside;apply incl
    rcases mem_union.mp free with core|aux
    · obtain ⟨_,bq⟩ := mem_inter.mp (flags_domain _ _ _ core)
      let i : Q := ⟨B,bq⟩
      exact (mem_flags x earlyFlag i).mpr ⟨bq,by simpa [earlyFlag] using legal i (Or.inl ((mem_flags x Prod.fst i).mp core).2)⟩
    · obtain ⟨_,bq⟩ := mem_inter.mp (flags_domain _ _ _ aux)
      let i : Q := ⟨B,bq⟩
      exact (mem_flags x earlyFlag i).mpr ⟨bq,by simpa [earlyFlag] using legal i (Or.inr ((mem_flags x (fun z=>z.2.1) i).mp aux).2)⟩
  · obtain ⟨e,he,through⟩ := mem_biUnion.mp old
    exact ⟨e,he,(mem_filter.mp through).2⟩

end DesignThresholds.Process.Arrival
