module

public import DesignThresholds.DependentTrial

@[expose] public section

/-! A successful pivot history is measurable on the complete values of all
past physical indicators and the already used auxiliary coordinates. -/
noncomputable section
namespace DesignThresholds.Dependent
open Finset Bernoulli Precover
open scoped Classical
variable {E Ω I S : Type*} [DecidableEq E]

theorem fiber_union (U : Finset Ω) (P : Ω→Finset E) {R A v u : Finset E}
    (dis : Disjoint R A) (rv : v⊆R) (au : u⊆A) :
    fiber (fiber U P R v) P A u=fiber U P (R∪A) (v∪u) := by
  ext x
  simp only [fiber,mem_filter,inter_union_distrib_left]
  constructor
  · rintro ⟨⟨inU,prior⟩,new⟩
    exact ⟨inU,by rw [prior,new]⟩
  · rintro ⟨inU,eq⟩
    have split (e) := Finset.ext_iff.mp eq e
    simp only [mem_union,mem_inter] at split
    refine ⟨⟨inU,?_⟩,?_⟩ <;> ext e <;> simp only [mem_inter]
    · have sep := fun (er : e∈R) (ea : e∈A)=>disjoint_left.mp dis er ea
      specialize split e
      have vr := @rv e;have ua := @au e;tauto
    · have sep := fun (er : e∈R) (ea : e∈A)=>disjoint_left.mp dis er ea
      specialize split e
      have vr := @rv e;have ua := @au e;tauto

theorem step_if_safe (w : Ω→ℝ) (U : Finset Ω) (A : Finset E) (p err : ℝ) (safe : Ω→Prop)
    (bad : Ω→Finset E→Prop) (nn : ∀x∈U,0≤w x) (pn : 0≤p) (p1 : p≤1) (en : 0≤err)
    (test : (∃x∈U,safe x) → mixed w U A p (fun x H=>if bad x H then 1 else 0)≤mass w U*err) :
    mixed w U A p (fun x H=>if safe x ∧ bad x H then 1 else 0)≤mass w U*err := by
  by_cases possible : ∃x∈U,safe x
  · apply le_trans _ (test possible)
    apply mixed_mono nn A pn p1
    intro x _ H _
    by_cases b : bad x H <;> simp [b]
    split <;> norm_num
  · apply le_trans _ (mul_nonneg (mass_nonneg nn) en)
    apply le_of_eq
    apply (mixed_congr w U A p (h:=fun _ _=>0) ?_).trans
    · simp only [mixed_constant,mul_zero]
    · intro x hx H _
      simp [show ¬safe x from fun h=>possible ⟨x,hx,h⟩]

/-- Prefix induction for the actual trial. At a step, the entire observed
main value is fixed before testing the distribution at the next pivot. -/
theorem conditional_schedule (T : PivotTrial I E S) (w : Ω→ℝ) (U : Finset Ω) (P : Ω→Finset E)
    (Q₀ : Finset E) (safe : Ω→Prop) (p : ℝ) (δ : I→ℝ)
    (valid : List I→S→Prop) (scheduled : List I)
    (nn : ∀x∈U,0≤w x) (pn : 0≤p) (p1 : p≤1) (nonneg : ∀i∈scheduled,0≤δ i)
    (localBound : ∀ (past : List I) i rest s,past++(i::rest)=scheduled → valid past s →
      let Q := T.remaining past Q₀
      let R := Q₀\Q
      let A := T.pool Q i
      ∀v⊆R,(∃x∈fiber U P R v,safe x) →
      mixed w (fiber U P R v) A p (fun x H=>if T.fails i s ((P x∩A)∪H) then 1 else 0)≤mass w (fiber U P R v)*δ i)
    (advance : ∀ (past : List I) i rest s,past++(i::rest)=scheduled → valid past s → ∀H⊆T.pool (T.remaining past Q₀) i,
      ¬T.fails i s H → valid (past++[i]) (T.advance i s H))
    (s₀ : S) (start : valid [] s₀) : Conditional T w P safe p δ scheduled U Q₀ s₀ := by
  have go (L past : List I) (s : S) (order : past++L=scheduled) (ok : valid past s)
      (v : Finset E) (sub : v⊆Q₀\T.remaining past Q₀) :
      Conditional T w P safe p δ L (fiber U P (Q₀\T.remaining past Q₀) v) (T.remaining past Q₀) s := by
    induction L generalizing past s v with
    | nil => trivial
    | cons i L ih =>
      let Q := T.remaining past Q₀
      let R := Q₀\Q
      let A := T.pool Q i
      have inc : A⊆Q := filter_subset ..
      have inQ : Q⊆Q₀ := fun e he=>(T.mem_remaining past Q₀ e).mp he |>.1
      have dis : Disjoint R A := disjoint_left.mpr fun _ hR hA=>(mem_sdiff.mp hR).2 (inc hA)
      have next : T.remaining (past++[i]) Q₀=Q\A := by
        ext e
        simp only [PivotTrial.mem_remaining,PivotTrial.pool,Q,A,mem_sdiff,mem_filter,PivotTrial.mem_remaining,
          List.mem_append,List.mem_singleton]
        constructor
        · rintro ⟨eq,all⟩
          exact ⟨⟨eq,fun k hk=>all k (Or.inl hk)⟩,fun h=>all i (Or.inr rfl) h.2⟩
        · rintro ⟨base,away⟩
          refine ⟨base.1,?_⟩
          intro k hk
          rcases hk with h|rfl
          · exact base.2 k h
          · exact fun own=>away ⟨base,own⟩
      have nextR : Q₀\T.remaining (past++[i]) Q₀=R∪A := by
        rw [next]
        ext e
        simp only [R,mem_sdiff,mem_union]
        have old := @inQ e;have here := @inc e;tauto
      refine ⟨step_if_safe w _ A p (δ i) safe _ (fun x hx=>nn x (mem_filter.mp hx).1) pn p1
        (nonneg i (order ▸ List.mem_append.mpr (Or.inr (List.mem_cons_self ..)))) (localBound past i L s order ok v sub),?_⟩
      intro u hu H hh pass
      have newOrder : (past++[i])++L=scheduled := by simpa only [List.append_assoc,List.singleton_append] using order
      have step := advance past i L s order ok (u∪H) (union_subset hu hh) pass
      have vs : v∪u⊆Q₀\T.remaining (past++[i]) Q₀ := by rw [nextR];exact union_subset_union sub hu
      have later := ih (past++[i]) _ newOrder step (v∪u) vs
      rw [nextR,next] at later
      change Conditional _ _ _ _ _ _ _ (fiber (fiber U P R v) P A u) (Q\A) _
      rwa [fiber_union U P dis sub hu]
  simpa [PivotTrial.remaining,fiber] using go scheduled [] s₀ (by simp) start ∅ (empty_subset _)

end DesignThresholds.Dependent
