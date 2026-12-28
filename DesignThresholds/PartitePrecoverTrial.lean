module

public import DesignThresholds.PartitePrecoverSupport
public import DesignThresholds.PartitePivotUniform

@[expose] public section

/-! The ordered partite precover on its actual exposed Bernoulli coordinates. -/
noncomputable section
open scoped Classical
namespace DesignThresholds.Precover.Partite.Data
open Finset
variable {n q r lam : ℕ} {γ : ℝ} (D : Data q r lam n γ)

/-- The main indicators consulted by the precover, fixed before sampling. -/
def exposed := (partite q n q).filter (fun Q => ∃ S∈D.candidates,S⊆Q)

/-- A deterministic order of nondecreasing cardinality. -/
def schedule := D.candidates.toList.mergeSort (fun S T => decide (S.card≤T.card))

theorem schedule_nodup : D.schedule.Nodup :=
  (List.mergeSort_perm ..).nodup_iff.mpr D.candidates.nodup_toList

theorem schedule_finset : D.schedule.toFinset=D.candidates := by
  ext S
  rw [List.mem_toFinset]
  exact (List.mergeSort_perm ..).mem_iff.trans mem_toList

def success (x : Transcript q n) (S : Row q n) (H : Finset (Row q n)) : Prop :=
  ∃ Y⊆H, Batch (x.restrictions D) D.O r lam γ (residual (x.restrictions D) D.initial) D.marked S Y

def pick (x : Transcript q n) (S : Row q n) (H : Finset (Row q n)) :=
  if h : D.success x S H then h.choose else ∅

theorem pick_spec {x : Transcript q n} {S H} (ok : D.success x S H) :
    D.pick x S H⊆H ∧ Batch (x.restrictions D) D.O r lam γ (residual (x.restrictions D) D.initial)
      D.marked S (D.pick x S H) := by
  rw [pick,dite_eq_left ok]
  exact ok.choose_spec

def trial : PivotTrial (Row q n) (Row q n) (Transcript q n) where
  owns S Q := S⊆Q
  fails S x H := ¬D.success x S H
  advance S x H := x.extend S (D.pick x S H)

theorem actual_pool (x : Transcript q n) {S} (pivot : S∈D.candidates) :
    D.trial.pool (D.trial.remaining x.order D.exposed) S=(x.restrictions D).domain S := by
  ext Q
  rw [PivotTrial.owns_at]
  change (Q∈D.exposed ∧ S⊆Q ∧ ∀ k∈x.order,¬k⊆Q) ↔ _
  constructor
  · rintro ⟨h,sub,no⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp h).1,sub⟩,fun k hk => no k (List.mem_toFinset.mp hk)⟩
  · intro h
    obtain ⟨through,no⟩ := mem_filter.mp h
    obtain ⟨legal,part⟩ := mem_filter.mp through
    exact ⟨mem_filter.mpr ⟨legal,S,pivot,part⟩,part,fun k hk => no k (List.mem_toFinset.mpr hk)⟩

private theorem next_pool (x : Transcript q n) (S Y) :
    D.trial.remaining (x.extend S Y).order D.exposed =
      D.trial.remaining x.order D.exposed \ D.trial.pool (D.trial.remaining x.order D.exposed) S := by
  ext Q
  simp only [PivotTrial.mem_remaining,Transcript.extend,List.mem_append,List.mem_singleton,
    mem_sdiff,PivotTrial.pool,mem_filter,PivotTrial.mem_remaining]
  constructor
  · rintro ⟨inQ,no⟩
    exact ⟨⟨inQ,fun k h => no k (Or.inl h)⟩,fun h => no S (Or.inr rfl) h.2⟩
  · rintro ⟨base,no⟩
    refine ⟨base.1,?_⟩
    intro k hk
    rcases hk with h|rfl
    · exact base.2 k h
    · exact fun own => no ⟨base,own⟩

theorem conditional {a ψ C p : ℝ} (hr : 1≤r) (rq : r<q) (np : 0<n) (hg : 0<γ) (unit : γ≤1)
    (small : (q:ℝ)*γ≤1) (tiny : budgetCoeff q r lam*γ≤1/4) (large : max 1 (4*(lam:ℝ))≤γ*n)
    (ready : ∀ j,1≤j → j≤r → RankStep q r j lam a ψ γ C n)
    (hp : 0≤p) (hp' : p≤1) (rateBound : rate (q-r) n 1 (r+a+ψ)≤p)
    (L : List (Row q n)) (x : Transcript q n) (run : Run D x)
    (ok : ∀ S∈L,S∈D.candidates) (fresh : (x.order++L).Nodup) :
    D.trial.conditional p (fun S => C*Real.exp (-(a+S.card+ψ/4)*Real.log n)) L
      (D.trial.remaining x.order D.exposed) x := by
  induction L generalizing x with
  | nil => trivial
  | cons S L ih =>
    have pivot := ok S (List.mem_cons_self ..)
    have no : S∉x.past := fun h =>
      (List.nodup_append.mp fresh).2.2 S (List.mem_toFinset.mp h) S (List.mem_cons_self ..) rfl
    have clean := D.member_clean run.previous pivot no
    let stage := run.stage hr rq.le np hg unit small tiny large
    have positive (h : S∈D.marked) : 0<residual (x.restrictions D) D.initial S := by
      rw [run.marks h,ite_eq_right no]
      exact D.positiveMarked S h
    refine ⟨?_,?_⟩
    · rw [D.actual_pool x pivot]
      exact ready S.card (D.pivot_nonempty hr pivot) (D.pivot_rank pivot) (x.restrictions D) D.O D.initial
        D.marked S stage (D.pivot_legal pivot) clean positive (run.live_through pivot no) p hp hp' rateBound
    · intro H _ passed
      have yes : D.success x S H := Classical.not_not.mp passed
      let Y := D.pick x S H
      have next := Run.add run pivot no (D.pick_spec yes).2
      change D.trial.conditional _ _ _ _ (x.extend S Y)
      rw [←D.next_pool x S Y]
      apply ih (x.extend S Y) next (fun T hT => ok T (List.mem_cons_of_mem _ hT))
      simpa only [Transcript.extend,List.append_assoc,List.singleton_append] using fresh

private theorem finishes {x : Transcript q n} (run : Run D x) (L : List (Row q n))
    (ok : ∀ S∈L,S∈D.candidates) (fresh : (x.order++L).Nodup)
    (Q H : Finset (Row q n)) (success : ¬D.trial.bad L Q x H) :
    ∃ y : Transcript q n, Run D y ∧ y.past=x.past∪L.toFinset ∧ y.spent⊆x.spent∪H := by
  induction L generalizing x Q H with
  | nil => exact ⟨x,run,by simp,subset_union_left⟩
  | cons S L ih =>
    let pool := D.trial.pool Q S
    let Y := D.pick x S (H∩pool)
    have pivot := ok S (List.mem_cons_self ..)
    have no : S∉x.past := fun h =>
      (List.nodup_append.mp fresh).2.2 S (List.mem_toFinset.mp h) S (List.mem_cons_self ..) rfl
    have yes : D.success x S (H∩pool) := Classical.not_not.mp (fun h => success (Or.inl h))
    have spec := D.pick_spec yes
    have next : Run D (x.extend S Y) := Run.add run pivot no spec.2
    have nextFresh : ((x.extend S Y).order++L).Nodup := by
      simpa only [Transcript.extend,List.append_assoc,List.singleton_append] using fresh
    obtain ⟨y,valid,past,spent⟩ := ih next (fun T hT => ok T (List.mem_cons_of_mem _ hT)) nextFresh
      (Q \ pool) (H \ pool) (fun bad => success (Or.inr bad))
    refine ⟨y,valid,?_,?_⟩
    · rw [past,Transcript.past_extend,List.toFinset_cons]
      ext T
      simp only [mem_union,mem_insert]
      tauto
    · rw [Transcript.spent_extend _ no] at spent
      apply spent.trans
      exact union_subset (union_subset subset_union_left (spec.1.trans (inter_subset_left.trans subset_union_right)))
        (sdiff_subset.trans subset_union_right)

theorem complete_history {H : Finset (Row q n)} (pass : ¬D.trial.bad D.schedule D.exposed Transcript.empty H) :
    ∃ x : Transcript q n, Run D x ∧ x.past=D.candidates ∧ x.spent⊆H := by
  have out := D.finishes Run.start D.schedule (fun S hS => D.schedule_finset ▸ List.mem_toFinset.mpr hS)
    (by simpa [Transcript.empty] using D.schedule_nodup) D.exposed H pass
  simpa [D.schedule_finset] using out

end DesignThresholds.Precover.Partite.Data

namespace DesignThresholds.Precover.Partite
open Finset Bernoulli

/-- Summing the conditional inverse powers of n over at most
choose(q,j) n^j transversal pivots at rank j costs a constant. -/
theorem pivot_failures {q n r : ℕ} {E S : Type*} [DecidableEq E] (hn : 1≤n)
    (T : PivotTrial (Row q n) E S) (L : List (Row q n))
    (nodup : L.Nodup) (rank : ∀t∈L,t.card≤r) (legal : ∀t∈L,t∈partite q n t.card) (Q : Finset E) (s : S)
    {p : ℝ} (hp : 0≤p) (hp' : p≤1) (d C : ℝ) (hc : 0≤C)
    (valid : T.conditional p (fun t=> C*Real.exp (-(d+t.card)*Real.log n)) L Q s) :
    prob Q p (T.bad L Q s) ≤ ((r+1:ℕ):ℝ)*(2:ℝ)^q*C*Real.exp (-d*Real.log n) := by
  classical
  let w (t : Row q n) := C*Real.exp (-(d+t.card)*Real.log n)
  have total := T.failure_bound L Q s hp hp' w (fun _ _ => mul_nonneg hc (Real.exp_pos _).le) valid
  rw [←List.sum_toFinset w nodup,←sum_fiberwise_of_maps_to
    (t:=range (r+1)) (g:=(Finset.card : Row q n→ℕ))
    (fun t ht => mem_range.mpr (Nat.lt_succ_of_le (rank t (List.mem_toFinset.mp ht))))] at total
  have pos : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have each (j : ℕ) : (∑ t∈L.toFinset.filter (fun t => t.card=j), w t) ≤ (2:ℝ)^q*C*Real.exp (-d*Real.log n) := by
    let F := L.toFinset.filter (fun t => t.card=j)
    have sub : F⊆partite q n j := by
      intro t ht
      obtain ⟨inL,sz⟩ := mem_filter.mp ht
      exact sz ▸ legal t (List.mem_toFinset.mp inL)
    have size := card_le_card sub
    rw [card_partite] at size
    have size' := size.trans (Nat.mul_le_mul_right (n^j) (Nat.choose_le_two_pow q j))
    have eq (t : Row q n) (ht : t∈F) : w t=C*Real.exp (-(d+j)*Real.log n) := by
      simp only [w,(mem_filter.mp ht).2]
    rw [sum_congr rfl eq,sum_const,nsmul_eq_mul]
    have cap : (F.card:ℝ)≤(2:ℝ)^q*(n:ℝ)^j := by exact_mod_cast size'
    apply (mul_le_mul_of_nonneg_right cap (mul_nonneg hc (Real.exp_pos _).le)).trans_eq
    rw [show -(d+(j:ℝ))*Real.log n= -d*Real.log n - (j:ℝ)*Real.log n by ring,
      Real.exp_sub,Real.exp_natCast_mul,Real.exp_log pos]
    field_simp
  apply total.trans (le_trans (sum_le_sum (fun j _ => each j)) ?_)
  simp [mul_assoc]

end DesignThresholds.Precover.Partite
