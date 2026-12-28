module

public import DesignThresholds.DependentUniform
public import DesignThresholds.DependentPhysicalSchedule
public import DesignThresholds.DependentBulkTails

@[expose] public section

/-! The dependent precover runs the same physical pivot tape, and leaves the
full record of its main exposure available for the final bulk step. -/
noncomputable section
namespace DesignThresholds.Dependent
open Finset Filter Precover
open scoped Classical Topology

theorem global_loss {V Ω : Type*} [DecidableEq V] {w : Ω→ℝ} {U : Finset Ω} {P : Ω→Finset (Finset V)}
    {Q faces pivots : Finset (Finset V)} {n s : ℕ} {b a K budget : ℝ}
    (np : 1≤n) (bp : 0<b) (ap : 0<a) (kp : 0<K) (tol : 0≤budget) (nn : ∀x∈U,0≤w x)
    (ex : Exposure w U P Q (starFamily Q faces) budget (K*Real.log n/(n:ℝ)^s))
    (small : ∀e∈faces,((lostList Q pivots e).card:ℝ)≤lossListCutoff b a K*(n:ℝ)^s) :
    mass w (U.filter (fun x=>¬pastSafe Q faces pivots (P x) (b*Real.log n)))≤mass w U*(faces.card*(n:ℝ)^(-a)) := by
  have upper : Upper w U P Q (K*Real.log n/(n:ℝ)^s) := by
    have h := ex ∅ (empty_subset _) (fun e _=>Or.inr (by simpa only [inter_empty,card_empty,Nat.cast_zero] using tol)) ∅ (empty_subset _)
    simpa [fiber] using h
  have union := mass_cover nn faces (fun x=>¬pastSafe Q faces pivots (P x) (b*Real.log n))
    (fun e x=>b*Real.log n≤((P x∩lostList Q pivots e).card:ℝ)) (fun x _ h=>by simpa [pastSafe] using h)
  convert (union.trans ?_) using 1
  · congr 1; ext x; simp
  calc _ ≤ ∑_e∈faces,mass w U*(n:ℝ)^(-a) := sum_le_sum fun e he=>lose_list bp ap.le kp np nn upper
         ((filter_subset ..).trans (filter_subset ..)) (small e he)
       _ = _ := by simp [mul_left_comm]

theorem ordinary_precover_finite {q r lam n : ℕ} {b K τ a γ C p : ℝ} (hr : 1≤r) (rq : r<q) (np : 1≤n)
    (bp : 0<b) (kp : 0<K) (tp : 0<τ) (ap : 0<a) (gp : 0<γ) (unit : γ≤1)
    (tiny : ((r+1:ℕ):ℝ)*2^r*lam*γ≤1/4) (large : max 1 (4*(lam:ℝ))≤γ*n)
    (small : ((r+1:ℕ):ℝ)*2^r*γ^(r+1)≤min (τ/4) (lossListCutoff (b/4) a K))
    (ready : ∀j,1≤j → j≤r → OrdinaryStep q r j lam n b K τ a γ C)
    (pn : 0≤p) (p1 : p≤1) (pay : auxiliaryRate (q-r) n C≤p)
    (D : OrdinaryData q r lam n γ) {Ω : Type} (w : Ω→ℝ) (U : Finset Ω) (P : Ω→Finset (Finset (Fin n)))
    (nn : ∀x∈U,0≤w x) (legal : ∀x∈U,P x⊆ordinary n q)
    (ex : Exposure w U P (ordinary n q) (starFamily (ordinary n q) (ordinary n r)) (τ*(n:ℝ)^(q-r)) (K*Real.log n/(n:ℝ)^(q-r)))
    (initial : ∀x∈U,0<w x → ∀e∈ordinary n r,0<D.initial e → b*Real.log n≤degree (P x) e) :
    mixed w U D.exposed p (fun x H=>if D.trial.bad D.schedule D.exposed Transcript.empty ((P x∩D.exposed)∪H) then 1 else 0)
      ≤mass w U*((D.schedule.length+(ordinary n r).card)*(n:ℝ)^(-a)) := by
  let Q := ordinary n q
  let faces := ordinary n r
  let active := fun (past : List (Finset (Fin n))) (y : Transcript n)=>Run D y ∧ y.order=past
  have thin := ordinary_lists D gp.le
  have small' (e) (he : e∈faces) := (thin e he).trans (mul_le_mul_of_nonneg_right small (pow_nonneg (Nat.cast_nonneg n) _))
  have exposure : revealed Q D.schedule.toFinset=D.exposed := by rw [D.schedule_finset];rfl
  have prior {past rest : List (Finset (Fin n))} {S : Finset (Fin n)} (split : past++(S::rest)=D.schedule) : S∈D.candidates ∧ S∉past.toFinset := by
    have inS : S∈D.schedule := split ▸ List.mem_append.mpr (Or.inr (List.mem_cons_self ..))
    have nd := split.symm ▸ D.schedule_nodup
    exact ⟨D.schedule_finset ▸ List.mem_toFinset.mpr inS,fun h=>
      (List.nodup_append.mp nd).2.2 S (List.mem_toFinset.mp h) S (List.mem_cons_self ..) rfl⟩
  have bound := physical_schedule Q faces D.schedule D.trial (fun _ _=>Iff.rfl) active Transcript.empty
      ⟨Run.start,rfl⟩ w U P nn legal pn p1 (Real.rpow_nonneg (Nat.cast_nonneg n) (-a))
      (budget:=(τ/4)*(n:ℝ)^(q-r)) (lost:=(b/4)*Real.log n) ?_ ?_ ?_
  · rw [exposure,D.schedule_finset] at bound
    apply bound.trans
    apply le_trans (add_le_add (global_loss np (by positivity) ap kp (by positivity) nn ex
      (fun e he=>(small' e he).trans (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)))) le_rfl) (le_of_eq ?_)
    ring
  · intro e he
    rw [D.schedule_finset]
    exact (small' e he).trans (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity))
  · intro past S rest y split ok
    obtain ⟨run,rfl⟩ := ok
    obtain ⟨pivot,no⟩ := prior split
    have stage := run.stage rq.le gp unit tiny large
    have positive (h : S∈D.marked) : 0<residual (y.restrictions D) D.initial S := by
      rw [run.marks h,ite_eq_right (show S∉y.past from no)];exact D.positiveMarked S h
    dsimp only
    rw [exposure,D.actual_pool y pivot]
    intro v vv adm tested
    have priced := ready S.card (D.pivot_nonempty hr pivot) (D.pivot_rank pivot) (y.restrictions D) D.O D.initial D.marked S stage
      rfl (D.member_clean run.previous pivot no) positive (run.live_through pivot no) p pn p1 pay w U P _ v nn legal
      (filter_subset ..) vv ex adm initial tested
    apply le_trans _ priced
    apply mixed_mono (fun x hx=>nn x (mem_filter.mp hx).1) _ pn p1
    intro x _ H _
    let chosen := (P x∩(y.restrictions D).domain q S)∪H
    change (if D.trial.fails S y chosen then (1:ℝ) else 0) ≤ (if ¬∃Y⊆chosen,Batch (y.restrictions D) D.O q r lam γ (residual (y.restrictions D) D.initial) D.marked S Y then 1 else 0)
    by_cases yes : D.success y S chosen
    · have pass : ¬D.trial.fails S y chosen := not_not_intro yes
      rw [ite_eq_right pass];split <;>norm_num
    · have no : ¬∃Y⊆chosen,Batch (y.restrictions D) D.O q r lam γ (residual (y.restrictions D) D.initial) D.marked S Y := yes
      rw [ite_eq_left no];split <;>norm_num
  · intro past S rest y split ok H _ pass
    obtain ⟨run,rfl⟩ := ok
    obtain ⟨pivot,no⟩ := prior split
    have yes : D.success y S H := Classical.not_not.mp pass
    exact ⟨Run.add run pivot no (D.pick_spec yes).2,rfl⟩

theorem partite_precover_finite {q r lam n : ℕ} {b K τ a γ C p : ℝ} (hr : 1≤r) (rq : r<q) (np : 1≤n)
    (bp : 0<b) (kp : 0<K) (tp : 0<τ) (ap : 0<a) (gp : 0<γ) (unit : γ≤1)
    (qsmall : (q:ℝ)*γ≤1) (tiny : Partite.budgetCoeff q r lam*γ≤1/4) (large : max 1 (4*(lam:ℝ))≤γ*n)
    (small : ((r+1:ℕ):ℝ)*2^r*((q:ℝ)^r*(q*γ^(r+1)))≤min (τ/4) (lossListCutoff (b/4) a K))
    (ready : ∀j,1≤j → j≤r → PartiteStep q r j lam n b K τ a γ C)
    (pn : 0≤p) (p1 : p≤1) (pay : auxiliaryRate (q-r) n C≤p)
    (D : Partite.Data q r lam n γ) {Ω : Type} (w : Ω→ℝ) (U : Finset Ω) (P : Ω→Finset (Partite.Row q n))
    (nn : ∀x∈U,0≤w x) (legal : ∀x∈U,P x⊆partite q n q)
    (ex : Exposure w U P (partite q n q) (starFamily (partite q n q) (partite q n r)) (τ*(n:ℝ)^(q-r)) (K*Real.log n/(n:ℝ)^(q-r)))
    (initial : ∀x∈U,0<w x → ∀e∈partite q n r,0<D.initial e → b*Real.log n≤degree (P x) e) :
    mixed w U D.exposed p (fun x H=>if D.trial.bad D.schedule D.exposed Partite.Transcript.empty ((P x∩D.exposed)∪H) then 1 else 0)
      ≤mass w U*((D.schedule.length+(partite q n r).card)*(n:ℝ)^(-a)) := by
  let Q := partite q n q
  let faces := partite q n r
  let active := fun (past : List (Partite.Row q n)) (y : Partite.Transcript q n)=>Partite.Run D y ∧ y.order=past
  have thin := partite_lists D (by omega) gp.le
  have small' (e) (he : e∈faces) := (thin e he).trans (mul_le_mul_of_nonneg_right small (pow_nonneg (Nat.cast_nonneg n) _))
  have exposure : revealed Q D.schedule.toFinset=D.exposed := by rw [D.schedule_finset];rfl
  have prior {past rest : List (Partite.Row q n)} {S : Partite.Row q n} (split : past++(S::rest)=D.schedule) : S∈D.candidates ∧ S∉past.toFinset := by
    have inS : S∈D.schedule := split ▸ List.mem_append.mpr (Or.inr (List.mem_cons_self ..))
    have nd := split.symm ▸ D.schedule_nodup
    exact ⟨D.schedule_finset ▸ List.mem_toFinset.mpr inS,fun h=>
      (List.nodup_append.mp nd).2.2 S (List.mem_toFinset.mp h) S (List.mem_cons_self ..) rfl⟩
  have bound := physical_schedule Q faces D.schedule D.trial (fun _ _=>Iff.rfl) active Partite.Transcript.empty
      ⟨Partite.Run.start,rfl⟩ w U P nn legal pn p1 (Real.rpow_nonneg (Nat.cast_nonneg n) (-a))
      (budget:=(τ/4)*(n:ℝ)^(q-r)) (lost:=(b/4)*Real.log n) ?_ ?_ ?_
  · rw [exposure,D.schedule_finset] at bound
    apply bound.trans
    apply le_trans (add_le_add (global_loss np (by positivity) ap kp (by positivity) nn ex
      (fun e he=>(small' e he).trans (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)))) le_rfl) (le_of_eq ?_)
    ring
  · intro e he
    rw [D.schedule_finset]
    exact (small' e he).trans (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity))
  · intro past S rest y split ok
    obtain ⟨run,rfl⟩ := ok
    obtain ⟨pivot,no⟩ := prior split
    have stage := run.stage hr rq.le np gp unit qsmall tiny large
    have positive (h : S∈D.marked) : 0<Partite.residual (y.restrictions D) D.initial S := by
      rw [run.marks h,ite_eq_right (show S∉y.past from no)];exact D.positiveMarked S h
    dsimp only
    rw [exposure,D.actual_pool y pivot]
    intro v vv adm tested
    have priced := ready S.card (D.pivot_nonempty hr pivot) (D.pivot_rank pivot) (y.restrictions D) D.O D.initial D.marked ⟨S,D.pivot_legal pivot⟩ stage
      (D.member_clean run.previous pivot no) positive (run.live_through pivot no) p pn p1 pay w U P _ v nn legal
      (filter_subset ..) vv ex adm initial tested
    apply le_trans _ priced
    apply mixed_mono (fun x hx=>nn x (mem_filter.mp hx).1) _ pn p1
    intro x _ H _
    let chosen := (P x∩(y.restrictions D).domain S)∪H
    change (if D.trial.fails S y chosen then (1:ℝ) else 0) ≤ (if ¬∃Y⊆chosen,Partite.Batch (y.restrictions D) D.O r lam γ (Partite.residual (y.restrictions D) D.initial) D.marked S Y then 1 else 0)
    by_cases yes : D.success y S chosen
    · have pass : ¬D.trial.fails S y chosen := not_not_intro yes
      rw [ite_eq_right pass];split <;>norm_num
    · have no : ¬∃Y⊆chosen,Partite.Batch (y.restrictions D) D.O r lam γ (Partite.residual (y.restrictions D) D.initial) D.marked S Y := yes
      rw [ite_eq_left no];split <;>norm_num
  · intro past S rest y split ok H _ pass
    obtain ⟨run,rfl⟩ := ok
    obtain ⟨pivot,no⟩ := prior split
    have yes : D.success y S H := Classical.not_not.mp pass
    exact ⟨Partite.Run.add run pivot no (D.pick_spec yes).2,rfl⟩

end DesignThresholds.Dependent
