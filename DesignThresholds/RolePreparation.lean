module

public import DesignThresholds.Serving
public import DesignThresholds.PivotSample

@[expose] public section

/-! Preparation of the §6 roles on one pre-generated array of tagged physical blocks. -/
noncomputable section
namespace DesignThresholds.Shared
open Finset Bernoulli
open scoped Classical
universe u v
variable {I E V : Type*} [DecidableEq I] [DecidableEq E] [DecidableEq V]

/-- Exactly the retained physical blocks in the sample of one role. -/
def roleSample (host : Finset E) (H : Finset (I×E)) (i : I) := host.filter fun e => (i,e)∈H

/-- Common residuals and starting families on their own, simultaneously exposed role samples. -/
structure Prepared (roles : Finset I) (bd : E→Finset V) (host : Finset E) (H : Finset (I×E))
    (N : ℕ) (D ν C : ℝ) where
  K : I→Finset V
  family : I→Finset (Finset E)
  disjoint : ∀ i∈roles, ∀ j∈roles,i≠j → Disjoint (K i) (K j)
  small : ((roles.biUnion K).card:ℝ)≤ν*N
  physical : ∀ i∈roles,Pruning.support (family i)⊆host
  service : ∀ i∈roles,Pruning.AdaptiveService bd host (roleSample host H i) (K i) (family i) N D ν C

/-- The service loss remains valid at any larger tolerance. -/
theorem Pruning.AdaptiveService.relax {bd : E→Finset V} {host H : Finset E} {K : Finset V}
    {A : Finset (Finset E)} {N : ℕ} {D a b C : ℝ} (s : Pruning.AdaptiveService bd host H K A N D a C)
    (dab : a≤b) (hD : 0≤D) : Pruning.AdaptiveService bd host H K A N D b C :=
  {s with missing := fun h => (s.missing h).trans (mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_right dab (Nat.cast_nonneg N)) le_rfl) hD)}

private def tag (i : I) : E ↪ I×E := ⟨(i,·),fun _ _ h => congrArg Prod.snd h⟩

private def extend {roles : Finset I} {i : I} (fresh : i∉roles) {bd : E→Finset V} {host : Finset E}
    {R : Finset (I×E)} {H : Finset E} {N d : ℕ} {D ν a C : ℝ}
    (old : Prepared roles bd host R N D a C) (sub : R⊆roles ×ˢ host) (inHost : H⊆host)
    (next : ServingFamily bd host H (roles.biUnion old.K) d N D (ν/2) C)
    (hν : 0<ν) (hD : 0≤D) (small : a≤ν/2) :
    Prepared (insert i roles) bd host (R∪H.map (tag i)) N D ν C := by
  let K := Function.update old.K i next.residual.K
  let A := Function.update old.family i next.residual.family
  have before {j} (hj:j∈roles) : j≠i := fun eq => fresh (eq ▸ hj)
  have ks {j} (hj:j∈roles) : K j=old.K j := Function.update_of_ne (before hj) ..
  have fs {j} (hj:j∈roles) : A j=old.family j := Function.update_of_ne (before hj) ..
  have ku : roles.biUnion K=roles.biUnion old.K := biUnion_congr rfl (fun _ h => ks h)
  have prior (j) (hj:j∈roles) : Disjoint next.residual.K (old.K j) :=
    next.residual.avoids.1.mono_right (subset_biUnion_of_mem old.K hj)
  have readOld (j) (hj:j∈roles) : roleSample host (R∪H.map (tag i)) j=roleSample host R j := by
    apply filter_congr
    intro e _
    have no : (j,e)∉H.map (tag i) := by
      rintro h
      obtain ⟨_,_,eq⟩ := mem_map.mp h
      exact before hj (congrArg Prod.fst eq).symm
    simp [no]
  have readNew : roleSample host (R∪H.map (tag i)) i=H := by
    ext e
    have no : (i,e)∉R := fun h => fresh (mem_product.mp (sub h)).1
    simp only [roleSample,mem_filter,mem_union,no,false_or]
    change (e∈host ∧ tag i e∈H.map (tag i)) ↔ _
    simp only [mem_map',and_iff_right_iff_imp]
    exact fun h => inHost h
  refine ⟨K,A,?_,?_,?_,?_⟩
  · intro j hj k hk ne
    by_cases ji : j=i
    · subst j
      have ki : k≠i := Ne.symm ne
      have kh := (mem_insert.mp hk).resolve_left ki
      rw [ks kh,show K i=next.residual.K from Function.update_self ..]
      exact prior _ kh
    · have jh := (mem_insert.mp hj).resolve_left ji
      rw [ks jh]
      by_cases ki : k=i
      · subst k; rw [show K i=next.residual.K from Function.update_self ..]; exact (prior _ jh).symm
      · have kh := (mem_insert.mp hk).resolve_left ki
        rw [ks kh]; exact old.disjoint _ jh _ kh ne
  · rw [biUnion_insert,ku,show K i=next.residual.K from Function.update_self ..]
    have cap := Nat.cast_le (α:=ℝ).mpr (card_union_le next.residual.K (roles.biUnion old.K))
    rw [Nat.cast_add] at cap
    nlinarith only [cap,next.residual.small,old.small,mul_le_mul_of_nonneg_right small (Nat.cast_nonneg N (α:=ℝ)),mul_nonneg hν.le (Nat.cast_nonneg N (α:=ℝ))]
  · intro j hj
    by_cases ji : j=i
    · subst j; rw [show A i=next.residual.family from Function.update_self ..]; exact next.residual.physical
    · have jh := (mem_insert.mp hj).resolve_left ji
      rw [fs jh]; exact old.physical _ jh
  · intro j hj
    by_cases ji : j=i
    · subst j
      rw [readNew,show K i=next.residual.K from Function.update_self ..,
        show A i=next.residual.family from Function.update_self ..]
      exact next.service.relax (by linarith only [hν]) hD
    · have jh := (mem_insert.mp hj).resolve_left ji
      rw [ks jh,fs jh,readOld j jh]
      exact (old.service _ jh).relax (by linarith only [hν,small]) hD

/-- All host requirements shared across the role draws. -/
structure RoleHost [Fintype V] (bd : E→Finset V) (host : Finset E) (vertices U : Finset V)
    (d c : ℕ) (D p ω P₀ : ℝ) (N₀ : ℕ) : Prop where
  order : N₀≤U.card
  degree_pos : 0<D
  prob_le : p≤1
  rate : P₀≤p*D
  simple : Set.InjOn bd (host:Set E)
  size : vertices.card≤d*U.card
  slots : U⊆vertices
  inside : ∀ e∈host,bd e⊆vertices
  one : ∀ e∈host,(bd e∩U).card=1
  uniform : ∀ e∈host,(bd e).card=d
  codegree : ∀ x y,x≠y → (Greedy.through bd host x∩Greedy.through bd host y).card≤c
  small : c*Real.log U.card≤ω*D
  degrees : ∀ v∈vertices,(1-ω)*D≤(Greedy.through bd host v).card ∧ ((Greedy.through bd host v).card:ℝ)≤D

private theorem RoleHost.relax [Fintype V] {bd : E→Finset V} {host : Finset E} {vertices U : Finset V}
    {d c : ℕ} {D p ω ω' P P' : ℝ} {N N' : ℕ}
    (h : RoleHost bd host vertices U d c D p ω P N) (tol : ω≤ω') (rate : P'≤P) (order : N'≤N) :
    RoleHost bd host vertices U d c D p ω' P' N' :=
  { h with
    order := order.trans h.order
    rate := rate.trans h.rate
    small := h.small.trans (mul_le_mul_of_nonneg_right tol h.degree_pos.le)
    degrees := fun v hv => ⟨(mul_le_mul_of_nonneg_right (sub_le_sub_left tol 1) h.degree_pos.le).trans (h.degrees v hv).1,(h.degrees v hv).2⟩}

private theorem row_failure {roles : Finset I} {i : I} (fresh : i∉roles) (host : Finset E)
    (prior all : Finset (I×E)→Prop) {p a b : ℝ} (hp : 0≤p) (hp' : p≤1) (hb : 0≤b)
    (old : prob (roles ×ˢ host) p (fun R => ¬prior R)≤a)
    (step : ∀ R⊆roles ×ˢ host, prior R →
      prob host p (fun H => ¬all (R∪H.map (tag i)))≤b) :
    prob (insert i roles ×ˢ host) p (fun H => ¬all H)≤a+b := by
  let Q := roles ×ˢ host
  let row := host.map (tag i)
  have split : insert i roles ×ˢ host=Q∪row := by
    ext ⟨j,e⟩
    have act (x : E) : tag i x = (i,x) := rfl
    simp [Q,row,act,or_and_right,eq_comm]
    tauto
  have dis : Disjoint Q row := by
    apply disjoint_left.mpr
    rintro ⟨j,e⟩ he he'
    obtain ⟨_,_,eq⟩ := mem_map.mp he'
    have ij : i=j := congrArg Prod.fst eq
    exact fresh (ij ▸ (mem_product.mp he).1)
  rw [split,←expect_indicator,expect_union _ _ dis]
  have point (R) (hR:R⊆Q) : expect row p (fun F => if ¬all (R∪F) then 1 else 0) ≤
      (if ¬prior R then 1 else 0)+b := by
    rw [expect_map,expect_indicator]
    by_cases yes : prior R
    · simpa [yes] using step R hR yes
    · have bound := prob_mono_event (host:=host) hp hp' (B:=fun _=>True)
          (A:=fun H=>¬all (R∪H.map (tag i))) (fun _ _ _ => trivial)
      rw [prob_true] at bound
      simpa [yes] using bound.trans (le_add_of_nonneg_right hb)
  apply (expect_mono Q hp hp' point).trans
  rw [expect_add,expect_indicator,Bernoulli.expect_const]
  exact add_le_add old le_rfl

/-- Choose the accuracy of each preceding group after calibrating the
last role. The same pre-generated array realizes all services. -/
theorem prepare_roles (d : ℕ) (hd : 0<d) (roles : Finset I) {ν : ℝ} (hν : 0<ν) :
    ∃ ω : ℝ,0<ω ∧ ∃ P : ℝ,0<P ∧ ∃ N : ℕ, ∀ {E : Type u} {V : Type v}
      [DecidableEq E] [DecidableEq V] [Fintype V] (bd : E→Finset V) (host : Finset E)
      (vertices U : Finset V) (c : ℕ) (D p : ℝ), RoleHost bd host vertices U d c D p ω P N →
      prob (roles ×ˢ host) p (fun H => ¬Nonempty (Prepared roles bd host H U.card D ν (Pruning.serviceConstant d))) ≤
        roles.card*Real.exp (-((U.card:ℝ)^(1/3:ℝ))) := by
  induction roles using Finset.induction_on generalizing ν with
  | empty =>
    refine ⟨1,by norm_num,1,by norm_num,0,?_⟩
    intro E V _ _ _ bd host vertices U c D p data
    have always (H) : Nonempty (Prepared (∅:Finset I) bd host H U.card D ν (Pruning.serviceConstant d)) :=
      ⟨⟨fun _=>∅,fun _=>∅,by simp,by simpa using mul_nonneg hν.le (Nat.cast_nonneg U.card),by simp,by simp⟩⟩
    simp [always,prob]
  | @insert i roles fresh ih =>
    obtain ⟨ω₂,hω₂,P₂,hP₂,N₂,last⟩ := serving_with_constant.{u,v} d hd (show 0<ν/2 by positivity)
    let a := min (ν/2) ω₂
    have ha : 0<a := lt_min (by positivity) hω₂
    obtain ⟨ω₁,hω₁,P₁,hP₁,N₁,previous⟩ := ih ha
    refine ⟨min ω₁ ω₂,lt_min hω₁ hω₂,max P₁ P₂,hP₁.trans_le (le_max_left ..),max N₁ N₂,?_⟩
    intro E V _ _ _ bd host vertices U c D p data
    have priorHost := data.relax (min_le_left ..) (le_max_left ..) (le_max_left ..)
    have nextHost := data.relax (min_le_right ..) (le_max_right ..) (le_max_right ..)
    have hp : 0≤p := (pos_of_mul_pos_left (hP₂.trans_le nextHost.rate) data.degree_pos.le).le
    have past := previous bd host vertices U c D p priorHost
    have prob := row_failure fresh host _ (fun H => Nonempty (Prepared (insert i roles) bd host H U.card D ν (Pruning.serviceConstant d))) hp data.prob_le (Real.exp_pos _).le past (by
      intro R sub oldNon
      obtain ⟨old⟩ := oldNon
      let Z := roles.biUnion old.K
      have forbid : (Z.card:ℝ)≤ω₂*U.card := old.small.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (Nat.cast_nonneg _))
      have chance := last bd host vertices U Z D p c nextHost.order data.degree_pos data.prob_le nextHost.rate
        data.simple data.size data.slots data.inside data.one data.uniform data.codegree nextHost.small forbid nextHost.degrees
      apply le_trans _ chance
      apply prob_mono_event hp data.prob_le
      intro H hH failed
      rintro ⟨draw⟩
      exact failed ⟨extend fresh old sub hH draw hν data.degree_pos.le (min_le_left ..)⟩)
    simpa only [card_insert_of_notMem fresh,Nat.cast_add,Nat.cast_one,add_mul,one_mul] using prob

end DesignThresholds.Shared
