module

public import Mathlib.Data.Nat.Choose.Bounds

public import DesignThresholds.DependentLink
public import DesignThresholds.PartiteLink
public import DesignThresholds.Isolation

@[expose] public section

/-! Small overlap with a parent star transverse to the link pivot. Stars
through the pivot are transferred by the conditional link bound. -/
noncomputable section
namespace DesignThresholds.Dependent
open Finset
open scoped Classical
variable {E B : Type*} [DecidableEq E] [DecidableEq B]

theorem admissible_lift (lift : B ↪ E) (D' : Finset B) {R : Finset E} {stars : Finset (Finset E)}
    {old cross child total : ℝ} (initial : Admissible stars old R) (stars' : Finset (Finset B))
    (classify : ∀f∈stars,(∃g∈stars',g.map lift=f) ∨ ((f∩D'.map lift).card:ℝ)≤cross)
    (exactRoom : old+child≤total) (crossRoom : old+cross≤total) {S : Finset B} (sub : S⊆D')
    (next : Admissible stars' child S) : Admissible stars total (R∪S.map lift) := by
  intro f hf
  rcases initial f hf with all|little
  · exact Or.inl (all.trans subset_union_left)
  have cap (b : ℝ) (narrow : ((f∩S.map lift).card:ℝ)≤b) :
      ((f∩(R∪S.map lift)).card:ℝ)≤old+b := by
    rw [inter_union_distrib_left]
    have count := Nat.cast_le (α:=ℝ).mpr (card_union_le (f∩R) (f∩S.map lift))
    rw [Nat.cast_add] at count
    exact count.trans (add_le_add little narrow)
  rcases classify f hf with ⟨g,hg,eq⟩|short
  · rcases next g hg with whole|small
    · exact Or.inl (eq ▸ (map_subset_map.mpr whole).trans subset_union_right)
    · apply Or.inr
      apply (cap child ?_).trans exactRoom
      rw [←eq,←map_inter,card_map];exact small
  · exact Or.inr ((cap cross ((Nat.cast_le.mpr (card_le_card (inter_subset_inter_left (map_subset_map.mpr sub)))).trans short)).trans crossRoom)

private theorem cross_subset {V : Type*} [DecidableEq V] (host : Finset (Finset V)) (S e : Finset V) :
    star host e ∩ star host S ⊆ star host (S∪e) := by
  intro Q h
  obtain ⟨a,b⟩ := mem_inter.mp h
  exact mem_filter.mpr ⟨(mem_filter.mp a).1,union_subset (mem_filter.mp b).2 (mem_filter.mp a).2⟩

theorem ordinary_cross {q r n : ℕ} (np : 0<n) (S e : Finset (Fin n)) (rank : e.card=r) (away : ¬S⊆e) :
    (star (ordinary n q) e∩star (ordinary n q) S).card≤n^(q-r-1) := by
  have more : r<(S∪e).card := rank ▸ card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_right,fun eq=>away (eq.symm ▸ subset_union_left)⟩)
  apply (card_le_card (cross_subset _ S e)).trans
  by_cases size : (S∪e).card≤q
  · rw [card_ordinary_star _ size]
    exact (Nat.choose_le_pow ..).trans ((Nat.pow_le_pow_left (Nat.sub_le ..) _).trans (Nat.pow_le_pow_right np (by omega)))
  · have nil : star (ordinary n q) (S∪e)=∅ := eq_empty_iff_forall_notMem.mpr fun Q h=>size
        ((card_le_card (mem_filter.mp h).2).trans_eq (mem_ordinary.mp (mem_filter.mp h).1))
    simp [nil]

theorem partite_cross {q r n : ℕ} (np : 0<n) (S e : Finset (Fin q×Fin n)) (rank : e.card=r) (away : ¬S⊆e) :
    (star (partite q n q) e∩star (partite q n q) S).card≤n^(q-r-1) := by
  have more : r<(S∪e).card := rank ▸ card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_right,fun eq=>away (eq.symm ▸ subset_union_left)⟩)
  apply (card_le_card (cross_subset _ S e)).trans
  rw [card_partite_star]
  split
  · exact Nat.pow_le_pow_right np (by omega)
  · exact Nat.zero_le _

def starFamily {V : Type*} [DecidableEq V] (Q F : Finset (Finset V)) := F.image (star Q)

private theorem classify {V V' : Type*} [DecidableEq V] [DecidableEq V']
    (Q F : Finset (Finset V)) (Q' F' : Finset (Finset V')) (S : Finset V)
    (lift : Finset V' ↪ Finset V) (cross : ℕ) (domain : Q'.map lift=star Q S)
    (lifted : ∀e∈F,S⊆e → ∃f∈F',(star Q' f).map lift=star Q e)
    (foreign : ∀e∈F,¬S⊆e → (star Q e∩star Q S).card≤cross) :
    ∀f∈starFamily Q F,(∃g∈starFamily Q' F',g.map lift=f) ∨ ((f∩Q'.map lift).card:ℝ)≤cross := by
  intro f hf
  obtain ⟨e,he,rfl⟩ := mem_image.mp hf
  by_cases inc : S⊆e
  · obtain ⟨g,hg,eq⟩ := lifted e he inc
    exact Or.inl ⟨_,mem_image_of_mem _ hg,eq⟩
  · rw [domain];exact Or.inr (Nat.cast_le.mpr (foreign e he inc))

theorem ordinary_inherit {Ω : Type*} {w : Ω→ℝ} {U : Finset Ω} {q r n : ℕ} (np : 0<n)
    (S : Finset (Fin n)) (small : S.card≤r) (rq : r≤q) (P : Ω→Finset (Finset (Fin n)))
    {R value : Finset (Finset (Fin n))} {old child total p p' : ℝ}
    (nn : ∀x∈U,0≤w x) (sub : R⊆ordinary n q) (vsub : value⊆R) (pn : 0≤p) (inc : p≤p')
    (exposed : Admissible (starFamily (ordinary n q) (ordinary n r)) old R)
    (parent : Exposure w U P (ordinary n q) (starFamily (ordinary n q) (ordinary n r)) total p)
    (sameRoom : old+child≤total) (crossRoom : old+n^(q-r-1)≤total) :
    let Q := ordinary (n-S.card) (q-S.card)
    let F := ordinary (n-S.card) (r-S.card)
    Exposure w (fiber U P R value) (fun x=>link (Precover.liftEmbedding S) Q R (P x)) Q (starFamily Q F) child p' := by
  intro Q F
  have ranks : S.card+(q-S.card)=q := Nat.add_sub_of_le (small.trans rq)
  have domain : Q.map (Precover.liftEmbedding S)=star (ordinary n q) S := by
    simpa only [Q,star,empty_subset,filter_true,Precover.lift,map_empty,union_empty,ranks] using Precover.star_map S (q-S.card) ∅
  apply inherit parent nn (Precover.liftEmbedding S) Q (domain ▸ filter_subset ..) sub vsub _ _ pn inc
  apply admissible_lift _ _ exposed _ (classify _ _ Q F S _ (n^(q-r-1)) domain ?_ ?_) sameRoom
  · simpa only [Nat.cast_pow] using crossRoom
  · intro e he inc
    obtain ⟨f,rfl⟩ := Precover.exists_lift inc
    have sz := mem_ordinary.mp he
    rw [Precover.lift_card] at sz
    exact ⟨f,mem_ordinary.mpr (by omega),(Precover.star_map S (q-S.card) f).trans (by rw [ranks])⟩
  · intro e he away;exact ordinary_cross np S e (mem_ordinary.mp he) away

theorem partite_inherit {Ω : Type*} {w : Ω→ℝ} {U : Finset Ω} {q r n j : ℕ} (np : 0<n)
    (S : Precover.Partite.Pivot q n j) (small : j≤r) (rq : r≤q) (P : Ω→Finset (Finset (Fin q×Fin n)))
    {R value : Finset (Finset (Fin q×Fin n))} {old child total p p' : ℝ}
    (nn : ∀x∈U,0≤w x) (sub : R⊆partite q n q) (vsub : value⊆R) (pn : 0≤p) (inc : p≤p')
    (exposed : Admissible (starFamily (partite q n q) (partite q n r)) old R)
    (parent : Exposure w U P (partite q n q) (starFamily (partite q n q) (partite q n r)) total p)
    (sameRoom : old+child≤total) (crossRoom : old+n^(q-r-1)≤total) :
    let Q := partite (q-j) n (q-j)
    let F := partite (q-j) n (r-j)
    Exposure w (fiber U P R value) (fun x=>link S.embedding Q R (P x)) Q (starFamily Q F) child p' := by
  intro Q F
  have ranks : j+(q-j)=q := Nat.add_sub_of_le (small.trans rq)
  have domain : Q.map S.embedding=star (partite q n q) S.base := by
    simpa only [Q,star,empty_subset,filter_true,Precover.Partite.Pivot.lift,map_empty,union_empty,ranks] using S.star_map (q-j) ∅
  apply inherit parent nn S.embedding Q (domain ▸ filter_subset ..) sub vsub _ _ pn inc
  apply admissible_lift _ _ exposed _ (classify _ _ Q F S.base _ (n^(q-r-1)) domain ?_ ?_) sameRoom
  · simpa only [Nat.cast_pow] using crossRoom
  · intro e he inc
    obtain ⟨f,rfl⟩ := S.exists_lift he inc
    exact ⟨f,S.lift_transversal.mp (by rwa [Nat.add_sub_of_le small]),(S.star_map (q-j) f).trans (by rw [ranks])⟩
  · intro e he away;exact partite_cross np S.base e (mem_partite.mp he).1 away

end DesignThresholds.Dependent
