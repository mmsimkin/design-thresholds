module

public import DesignThresholds.PartitePrecoverData
public import DesignThresholds.PartiteTerminal

@[expose] public section

/-! Chronological partite precover batches and the physical packing through
each successful prefix. -/
noncomputable section
open scoped Classical
namespace DesignThresholds.Precover.Partite
open Finset Cascade
variable {n q r lam : ℕ} {γ : ℝ}

structure Transcript (q n : ℕ) where
  order : List (Row q n)
  batch : Row q n→Finset (Row q n)

namespace Transcript
def empty : Transcript q n := ⟨[],fun _ => ∅⟩

def past (x : Transcript q n) := x.order.toFinset

def spent (x : Transcript q n) := x.past.biUnion x.batch

def restrictions (x : Transcript q n) (D : Data q r lam n γ) : Restrictions q n :=
  ⟨D.forbidden,x.spent,x.past,D.special⟩

def extend (x : Transcript q n) (S : Row q n) (Y : Finset (Row q n)) : Transcript q n :=
  ⟨x.order++[S],Function.update x.batch S Y⟩

@[simp] theorem past_extend (x : Transcript q n) (S Y) : (x.extend S Y).past=insert S x.past := by
  ext t; simp [past,extend]

theorem old_batch {x : Transcript q n} {S Y t} (fresh : S∉x.past) (h : t∈x.past) :
    (x.extend S Y).batch t=x.batch t := Function.update_of_ne (ne_of_mem_of_not_mem h fresh) ..

theorem spent_extend (x : Transcript q n) {S Y} (fresh : S∉x.past) :
    (x.extend S Y).spent=x.spent∪Y := by
  classical
  unfold spent
  rw [past_extend,biUnion_insert]
  have eq : x.past.biUnion (x.extend S Y).batch=x.past.biUnion x.batch :=
    biUnion_congr rfl (fun _ ht => old_batch fresh ht)
  rw [eq,union_comm]
  simp [extend]

@[simp] theorem spent_empty : (empty (q:=q) (n:=n)).spent=∅ := by simp [empty,spent,past]
@[simp] theorem past_empty : (empty (q:=q) (n:=n)).past=∅ := rfl

end Transcript

/-- A successful prefix stores the physical indices and the actual batch
at each distinct pivot. Its definition uses no probabilistic premise. -/
inductive Run (D : Data q r lam n γ) : Transcript q n→Prop
  | start : Run D Transcript.empty
  | add {x S Y} : Run D x → S∈D.candidates → S∉x.past →
      Batch (x.restrictions D) D.O r lam γ (residual (x.restrictions D) D.initial) D.marked S Y →
      Run D (x.extend S Y)

namespace Run
variable {D : Data q r lam n γ} {x : Transcript q n}

theorem nodup (run : Run D x) : x.order.Nodup := by
  induction run with
  | start => exact List.nodup_nil
  | @add x S Y run _ fresh _ ih =>
    apply List.nodup_append.mpr ⟨ih,by simp,?_⟩
    intro u hu v hv
    obtain rfl := List.mem_singleton.mp hv
    exact ne_of_mem_of_not_mem (List.mem_toFinset.mpr hu) fresh

theorem previous (run : Run D x) : x.past⊆D.candidates := by
  induction run with
  | start => simp
  | add _ rec _ _ ih => rw [Transcript.past_extend]; exact insert_subset rec ih

theorem disjoint_used {x : Transcript q n} {S Y} (b :
    Batch (x.restrictions D) D.O r lam γ (residual (x.restrictions D) D.initial) D.marked S Y) :
    Disjoint x.spent Y := by
  apply disjoint_left.mpr
  intro Q used selected
  exact (b.allowed Q selected).2.2 (Or.inr (Or.inl used))

theorem degree_extend {x : Transcript q n} {S Y} (fresh : S∉x.past) (b :
    Batch (x.restrictions D) D.O r lam γ (residual (x.restrictions D) D.initial) D.marked S Y)
    (e : Row q n) : degree (x.extend S Y).spent e=degree x.spent e+degree Y e := by
  rw [Transcript.spent_extend _ fresh]
  unfold degree
  rw [filter_union,card_union_of_disjoint ((disjoint_used b).mono (filter_subset ..) (filter_subset ..))]

theorem feasible (run : Run D x) : x.spent⊆partite q n q ∧ ∀ e∈partite q n r, degree x.spent e≤D.initial e := by
  induction run with
  | start => simp [degree]
  | @add x S Y _ _ fresh batch ih =>
    refine ⟨?_,?_⟩
    · rw [Transcript.spent_extend _ fresh]
      exact union_subset ih.1 (fun Q hQ => (batch.allowed Q hQ).1)
    · intro e he
      rw [degree_extend fresh batch]
      have b : degree Y e≤D.initial e-degree x.spent e := batch.fit e he
      have old := ih.2 e he
      omega

theorem physical_batches (run : Run D x) :
    ∀ S∈x.past,x.batch S⊆partite q n q ∧ (∀ Q∈x.batch S,S⊆Q) ∧ ∀ e∈partite q n r,degree (x.batch S) e≤lam := by
  induction run with
  | start => simp
  | @add x S Y run _ fresh batch ih =>
    intro t ht
    rw [Transcript.past_extend] at ht
    rcases mem_insert.mp ht with rfl|older
    · simp only [Transcript.extend,Function.update_self]
      exact ⟨fun Q hQ => (batch.allowed Q hQ).1,fun Q hQ => (batch.allowed Q hQ).2.1,
        fun e he => (batch.fit e he).trans ((Nat.sub_le ..).trans (D.host.bounded e))⟩
    · rw [Transcript.old_batch fresh older]
      exact ih _ older

theorem counted_load (run : Run D x) (T : Row q n) :
    degree x.spent T=(x.order.map (fun S => degree (x.batch S) T)).sum := by
  induction run with
  | start => simp [Transcript.empty,degree,Transcript.spent,Transcript.past]
  | @add x S Y run _ fresh batch ih =>
    rw [degree_extend fresh batch,ih]
    change _ = ((x.order++[S]).map _).sum
    rw [List.map_append,List.sum_append]
    have old : x.order.map (fun s => degree ((x.extend S Y).batch s) T)=x.order.map (fun s => degree (x.batch s) T) :=
      List.map_congr_left (fun s hs => by rw [Transcript.old_batch fresh (List.mem_toFinset.mpr hs)])
    rw [old]
    simp [Transcript.extend]

private theorem checks_congr {I : Type*} (L : List I) (big : I→Prop) (a b : I→ℝ) (θ x : ℝ)
    (agree : ∀ i∈L,a i=b i) :
    budgetChecks big a θ L x ↔ budgetChecks big b θ L x := by
  induction L generalizing x with
  | nil => rfl
  | cons i L ih =>
    simp only [budgetChecks,agree i (List.mem_cons_self ..)]
    rw [ih _ (fun j hj => agree j (List.mem_cons_of_mem _ hj))]

private theorem checks_append {I : Type*} (L M : List I) (big : I→Prop) (cost : I→ℝ) (θ x : ℝ) :
    budgetChecks big cost θ (L++M) x ↔ budgetChecks big cost θ L x ∧
      budgetChecks big cost θ M (x+(L.map cost).sum) := by
  induction L generalizing x with
  | nil => simp [budgetChecks]
  | cons i L ih =>
    simp only [List.cons_append,budgetChecks,List.map_cons,List.sum_cons,ih,and_assoc,add_assoc]

theorem spent_sum (run : Run D x) (T : Row q n) :
    (degree x.spent T:ℝ)=∑ S∈x.past,(degree (x.batch S) T:ℝ) := by
  exact_mod_cast (run.counted_load T).trans (List.sum_toFinset _ run.nodup).symm

/-- Chronological half-budget checks follow from permission of the chosen
physical blocks. An eventual clean set was clean at every earlier batch. -/
theorem budget_history (run : Run D x) {T : Row q n} (rank : T.card<r) :
    budgetChecks (fun S => r<(S∪T).card) (fun S => (degree (x.batch S) T:ℝ))
      ((γ*n)^(r-T.card)/2) x.order 0 := by
  induction run with
  | start => trivial
  | @add x S Y run _ fresh b ih =>
    let big (P : Row q n) := r<(P∪T).card
    let cost (P : Row q n) := (degree ((x.extend S Y).batch P) T:ℝ)
    let θ := (γ*n)^(r-T.card)/2
    change budgetChecks big cost θ (x.order++[S]) 0
    rw [checks_append]
    have agree (P) (hP : P∈x.order) : cost P=(degree (x.batch P) T:ℝ) := by
      dsimp only [cost]
      rw [Transcript.old_batch fresh (List.mem_toFinset.mpr hP)]
    refine ⟨(checks_congr x.order _ cost _ θ 0 agree).mpr ih,?_,by trivial⟩
    intro over hit
    have pos : 0<degree Y T := by simpa [cost,Transcript.extend] using hit
    obtain ⟨Q,hQ⟩ := card_pos.mp pos
    obtain ⟨inY,through⟩ := mem_filter.mp hQ
    have eq : (x.order.map cost).sum=(degree x.spent T:ℝ) := by
      rw [List.map_congr_left agree,←List.sum_toFinset _ run.nodup,run.spent_sum]
      rfl
    rw [zero_add,eq]
    by_contra! high
    have sat : T∈saturated r γ x.spent := mem_filter.mpr ⟨mem_univ _,rank,high⟩
    exact (b.allowed Q inY).2.2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨T,sat,through,over⟩))))

theorem load (qp : 1≤q) (np : 0<n) (rq : r≤q) (hg : 0<γ) (unit : γ≤1)
    (tiny : budgetCoeff q r lam*γ≤1/4) (large : max 1 (4*(lam:ℝ))≤γ*n)
    (run : Run D x) (T : Row q n) (rank : T.card<r) (good : Survives (initialHoles (partite q n) D.O r ∪ x.past) T) :
    (degree x.spent T:ℝ)≤(γ*n)^(r-T.card) := by
  rw [run.spent_sum]
  exact prefix_load qp np T x.order run.nodup x.batch rq rank hg unit tiny large
    (fun S h => good S (mem_union_right _ (List.mem_toFinset.mpr h)))
    (fun _ h => D.pivot_rank (run.previous (List.mem_toFinset.mpr h)))
    (fun R => by
      have low := D.past_ridge hg.le qp run.previous R
      have eq : (x.past.filter (fun S=>S.card=R.card+1)).filter (R⊆·) =
          x.past.filter (fun S=>S.card=R.card+1 ∧ R⊆S) := by ext t;simp [and_assoc]
      change (((x.past.filter (fun S=>S.card=R.card+1)).filter (R⊆·)).card:ℝ)≤_
      rw [eq];exact low) (fun S h => (run.physical_batches S (List.mem_toFinset.mpr h)).1)
    (fun S h => (run.physical_batches S (List.mem_toFinset.mpr h)).2.1)
    (fun S h => (run.physical_batches S (List.mem_toFinset.mpr h)).2.2) (run.budget_history rank)

/-- The per-pivot analytic and density results can now be applied to every
successful prefix of the actual prescribed experiment. -/
theorem stage (hr : 1≤r) (rq : r≤q) (np : 0<n) (hg : 0<γ) (unit : γ≤1) (small : (q:ℝ)*γ≤1)
    (tiny : budgetCoeff q r lam*γ≤1/4) (large : max 1 (4*(lam:ℝ))≤γ*n)
    (run : Run D x) : Stage q r lam γ D.O D.initial (x.restrictions D) := by
  have qp := hr.trans rq
  refine ⟨D.host,D.balanced,D.special_rank,fun _ h => D.pivot_rank (run.previous h),?_,?_,run.feasible.1,run.feasible.2,
    run.load qp np rq hg unit tiny large⟩
  · intro T
    apply (D.past_ridge hg.le qp run.previous T).trans
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg n)
    have cut : γ^r≤γ := by simpa only [pow_one] using pow_le_pow_of_le_one hg.le unit hr
    have bound := (mul_le_mul_of_nonneg_left cut (Nat.cast_nonneg q)).trans small
    rw [pow_succ,←mul_assoc]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right bound hg.le
  · apply Bulk.Partite.top_load D.special_rank (by positivity)
    intro T rk
    have sz := (mem_partite.mp rk).1
    exact (D.special_ridge hg.le unit T (by omega)).trans_eq (by ring)

end Run
end DesignThresholds.Precover.Partite
