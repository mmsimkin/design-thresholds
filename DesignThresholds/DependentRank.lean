module

public import DesignThresholds.DependentPivot
public import DesignThresholds.DependentTrial
public import DesignThresholds.PivotUniform
public import DesignThresholds.PartitePivotUniform

@[expose] public section

/-! One ordinary or partite nonterminal pivot of Proposition 16. The local
induction input applies to the entire conditional main law. The independent
auxiliary may be reused on disjoint physical domains across these calls. -/
noncomputable section
namespace DesignThresholds.Dependent
open Finset Precover
open scoped Classical

/-- The conclusion of the dependent input at a single order and tolerance. -/
def AtOrder {V : Type} [DecidableEq V] (ambient : ℕ→Finset (Finset V)) (classes : Finset (Finset V))
    (congruent : (Finset V→ℕ)→Prop) (q r lam n : ℕ) (ζ aux main budget degreeMin error : ℝ) : Prop :=
  ∀ (O : Set (Finset V)) (m : Finset V→ℕ) (Z : Finset (Finset V)),
    Robust.Instance ambient classes q r lam n ζ O m Z → congruent m →
    ∀ {Ω : Type} (w : Ω→ℝ) (U : Finset Ω) (P : Ω→Finset (Finset V)),
    (∀x∈U,0≤w x) → (∀x∈U,P x⊆ambient q) →
    Exposure w U P (ambient q) (starFamily (ambient q) (ambient r)) budget main →
    (∀x∈U,0<w x → ∀e∈ambient r,0<m e → degreeMin≤degree (P x) e) →
    failure w U P (ambient q) (ambient r) Z m aux≤mass w U*error

theorem ordinary_rank_call {q r n lam : ℕ} {γ ζ aux p old child total rate childRate minD childD lost err : ℝ}
    {O : Set (Finset (Fin n))} {m₀ : Finset (Fin n)→ℕ} {F : Restrictions n} (st : Stage q r lam γ O m₀ F)
    (S : Finset (Fin n)) (jr : S.card<r) (rq : r<q) (nn' : 1≤n) (gp : 0<γ) (unit : γ≤1)
    (large : (lam:ℝ)≤γ*n) (zp : 0≤ζ)
    (extTol : extensionCoeff q r*γ*n≤ζ*(n-S.card:ℕ))
    (forbTol : exclusionCoeff q r*γ*(n:ℝ)^(q-r)≤ζ*(n-S.card:ℕ)^(q-r))
    (clean : Clean O r F.past S)
    (support : ∀e,S⊆e → residual F m₀ e≠0 → e.card=r ∧ Clean O r F.past e)
    (lower : AtOrder (ordinary (n-S.card)) {univ} (Robust.OrdinaryDivisible (q-S.card) (r-S.card) (n-S.card))
      (q-S.card) (r-S.card) lam (n-S.card) ζ aux childRate child childD err)
    {Ω : Type} (w : Ω→ℝ) (U : Finset Ω) (P : Ω→Finset (Finset (Fin n))) {R value : Finset (Finset (Fin n))}
    (nn : ∀x∈U,0≤w x) (legal : ∀x∈U,P x⊆ordinary n q) (rv : R⊆ordinary n q) (vv : value⊆R)
    (past : Admissible (starFamily (ordinary n q) (ordinary n r)) old R)
    (ex : Exposure w U P (ordinary n q) (starFamily (ordinary n q) (ordinary n r)) total rate)
    (rn : 0≤rate) (rates : rate≤childRate) (room : old+child≤total) (cross : old+n^(q-r-1)≤total)
    (initial : ∀x∈U,0<w x → ∀e∈ordinary n r,0<m₀ e → minD≤degree (P x) e)
    (tested : ∀e,S⊆e → residual F m₀ e≠0 → (degree value e:ℝ)≤lost)
    (degrees : childD+lost≤minD) (an : 0≤aux) (pay : aux≤p) (p1 : p≤1) (marked : Finset (Finset (Fin n))) :
    mixed w (fiber U P R value) (F.domain q S) p (fun x H=>
      if ¬∃Y⊆(P x∩F.domain q S)∪H,Batch F O q r lam γ (residual F m₀) marked S Y then 1 else 0)
      ≤mass w (fiber U P R value)*err := by
  let Q' := ordinary (n-S.card) (q-S.card)
  let m := residual F m₀
  let B := F.linkPool q r m S
  let Z := F.linkForbidden O q r lam γ m S
  let V := fiber U P R value
  let ι := liftEmbedding S
  let P' := fun x=>link ι Q' R (P x)
  have sq := jr.le.trans rq.le
  have newEx := ordinary_inherit nn' S jr.le rq.le P nn rv vv rn rates past ex room cross
  have inU {x} (hx : x∈V) : x∈U := (mem_filter.mp hx).1
  have degs (x) (hx : x∈V) (pos : 0<w x) (f) (_hf : f∈ordinary (n-S.card) (r-S.card)) (dpos : 0<m (lift S f)) :
      childD≤degree (P' x) f := by
    have base := base_subset S f
    have er := (support _ base dpos.ne').1
    have md : 0<m₀ (lift S f) := dpos.trans_le (Nat.sub_le ..)
    have bound := initial x (inU hx) pos _ (mem_ordinary.mpr er) md
    have count := link_star ι (R:=R) (legal x (inU hx)) ((star_map S (q-S.card) f).trans (by rw [Nat.add_sub_of_le sq]))
    rw [(mem_filter.mp hx).2] at count
    have num : (degree (P' x) f:ℝ)+degree value (lift S f)=degree (P x) (lift S f) := by exact_mod_cast count
    linarith only [tested _ base dpos.ne',degrees,bound,num]
  have cert := lower _ _ _ (st.link_instance rq gp unit nn' large S jr clean support zp extTol forbTol)
    (divisible_link S jr.le (Robust.ordinaryDivisible_sub_degree st.divisible st.blocks st.fit)) w V P'
    (fun x hx=>nn x (inU hx)) (fun _ _=>filter_subset ..) newEx degs
  apply le_trans _ cert
  unfold mixed failure
  apply sum_le_sum
  intro x hx
  apply mul_le_mul_of_nonneg_left _ (nn x (inU hx))
  rw [Bernoulli.expect_indicator]
  apply assigned_probability ι Q' B Z _ _ _ R _ (filter_subset ..) (F.link_pool_domain m S sq)
    (fun t ht out=>F.outside_pool O γ m S sq ht out)
  · intro Y ys cov
    have ok := fun t (ht : t∈Y)=>F.usable_pool sq (ys ht)
    have packing := lift_packing S jr.le rq.le m (fun e=>(Nat.sub_le ..).trans (st.host.bounded e)) Y
      (ys.trans (sdiff_subset.trans (filter_subset ..))) cov (fun t ht f sub rank side=>(F.usable_side (ok t ht) sub rank side).1)
    refine ⟨?_,packing.2.2,?_⟩
    · intro t ht
      obtain ⟨t,hit,rfl⟩ := mem_map.mp ht
      exact ⟨packing.1 (mem_map_of_mem _ hit),base_subset ..,ok t hit⟩
    · intro e he se
      have ne : S≠e := fun eq=>jr.ne (eq ▸ mem_ordinary.mp he)
      have same : degree (Y.map ι) e=residual F m₀ e := packing.2.1 e he se
      simp [ne,same]
  · exact an
  · exact pay
  · exact p1

theorem partite_rank_call {q r n j lam : ℕ} {γ ζ aux p old child total rate childRate minD childD lost err : ℝ}
    {O : Set (Partite.Row q n)} {m₀ : Partite.Row q n→ℕ} {F : Partite.Restrictions q n} (st : Partite.Stage q r lam γ O m₀ F)
    (S : Partite.Pivot q n j) (jr : j<r) (rq : r<q) (nn' : 1≤n) (gp : 0<γ) (unit : γ≤1)
    (large : (lam:ℝ)≤γ*n)
    (extTol : Partite.extensionCoeff q r*γ≤ζ)
    (forbTol : Partite.Restrictions.exclusionCoeff q r*γ≤ζ)
    (clean : Cascade.Survives (F.records r O) S.base)
    (support : ∀e,S.base⊆e → Partite.residual F m₀ e≠0 → e∈partite q n r ∧ Cascade.Survives (F.records r O) e)
    (lower : AtOrder (partite (q-j) n) (Robust.partClasses (q-j) n) (Robust.Balanced (q-j) (r-j) n)
      (q-j) (r-j) lam n ζ aux childRate child childD err)
    {Ω : Type} (w : Ω→ℝ) (U : Finset Ω) (P : Ω→Finset (Partite.Row q n)) {R value : Finset (Partite.Row q n)}
    (nn : ∀x∈U,0≤w x) (legal : ∀x∈U,P x⊆partite q n q) (rv : R⊆partite q n q) (vv : value⊆R)
    (past : Admissible (starFamily (partite q n q) (partite q n r)) old R)
    (ex : Exposure w U P (partite q n q) (starFamily (partite q n q) (partite q n r)) total rate)
    (rn : 0≤rate) (rates : rate≤childRate) (room : old+child≤total) (cross : old+n^(q-r-1)≤total)
    (initial : ∀x∈U,0<w x → ∀e∈partite q n r,0<m₀ e → minD≤degree (P x) e)
    (tested : ∀e,S.base⊆e → Partite.residual F m₀ e≠0 → (degree value e:ℝ)≤lost)
    (degrees : childD+lost≤minD) (an : 0≤aux) (pay : aux≤p) (p1 : p≤1) (marked : Finset (Partite.Row q n)) :
    mixed w (fiber U P R value) (F.domain S.base) p (fun x H=>
      if ¬∃Y⊆(P x∩F.domain S.base)∪H,Partite.Batch F O r lam γ (Partite.residual F m₀) marked S.base Y then 1 else 0)
      ≤mass w (fiber U P R value)*err := by
  let Q' := partite (q-j) n (q-j)
  let m := Partite.residual F m₀
  let B := F.linkPool r m S
  let Z := F.linkForbidden r lam γ O m S
  let V := fiber U P R value
  let ι := S.embedding
  let P' := fun x=>link ι Q' R (P x)
  have sq := jr.le.trans rq.le
  have newEx := partite_inherit nn' S jr.le rq.le P nn rv vv rn rates past ex room cross
  have inU {x} (hx : x∈V) : x∈U := (mem_filter.mp hx).1
  have degs (x) (hx : x∈V) (pos : 0<w x) (f) (_hf : f∈partite (q-j) n (r-j)) (dpos : 0<m (S.lift f)) :
      childD≤degree (P' x) f := by
    have base : S.base⊆S.lift f := subset_union_left
    have er := (support _ base dpos.ne').1
    have md : 0<m₀ (S.lift f) := dpos.trans_le (Nat.sub_le ..)
    have bound := initial x (inU hx) pos _ er md
    have count := link_star ι (R:=R) (legal x (inU hx)) ((S.star_map (q-j) f).trans (by rw [Nat.add_sub_of_le sq]))
    rw [(mem_filter.mp hx).2] at count
    have num : (degree (P' x) f:ℝ)+degree value (S.lift f)=degree (P x) (S.lift f) := by exact_mod_cast count
    linarith only [tested _ base dpos.ne',degrees,bound,num]
  have cert := lower _ _ _ (st.link_instance jr rq gp unit nn' large S clean support extTol forbTol)
    (S.balanced_link jr.le (Robust.balanced_sub_degree st.balanced st.blocks st.fit)) w V P'
    (fun x hx=>nn x (inU hx)) (fun _ _=>filter_subset ..) newEx degs
  apply le_trans _ cert
  unfold mixed failure
  apply sum_le_sum
  intro x hx
  apply mul_le_mul_of_nonneg_left _ (nn x (inU hx))
  rw [Bernoulli.expect_indicator]
  apply assigned_probability ι Q' B Z _ _ _ R _ (filter_subset ..) (F.link_pool_domain m S sq)
    (fun t ht out=>F.outside_pool O γ m S jr.le sq ht out)
  · intro Y ys cov
    have ok := fun t (ht : t∈Y)=>F.usable_pool S sq (ys ht)
    have packing := Partite.lift_packing S jr.le rq.le m (fun e=>(Nat.sub_le ..).trans (st.host.bounded e)) Y
      (ys.trans (sdiff_subset.trans (filter_subset ..))) cov (fun t ht f sub rank side=>(F.usable_side (ok t ht) sub rank side).1)
    refine ⟨?_,packing.2.2,?_⟩
    · intro t ht
      obtain ⟨t,hit,rfl⟩ := mem_map.mp ht
      exact ⟨packing.1 (mem_map_of_mem _ hit),subset_union_left,ok t hit⟩
    · intro e he se
      have ne : S.base≠e := fun eq=>jr.ne (((mem_partite.mp S.rank).1.symm.trans (congrArg Finset.card eq)).trans (mem_partite.mp he).1)
      have same : degree (Y.map ι) e=Partite.residual F m₀ e := packing.2.1 e he se
      simp [ne,same]
  · exact an
  · exact pay
  · exact p1

end DesignThresholds.Dependent
