module

public import DesignThresholds.PrecoverTrial

@[expose] public section

/-! The ordinary precover lemma of §3, conditional only on the robust
decomposition theorem in the strictly lower ranks. -/
noncomputable section
open scoped Classical
open Filter Topology
namespace DesignThresholds.Precover
open Finset
variable {n q r lam : ℕ} {γ : ℝ}
namespace OrdinaryData
variable (D : OrdinaryData q r lam n γ)

/-- All deterministic conclusions about the actual physical packing,
including the exact residual defect coefficient. -/
structure Packing (Y : Finset (Finset (Fin n))) : Prop where
  legal : Y ⊆ ordinary n q \ D.forbidden
  fit : ∀ e∈ordinary n r,degree Y e≤D.initial e
  protects : ∀ e∈D.protectedFaces,degree Y e=0
  marks : ∀ e∈D.marked,D.initial e-degree Y e=1
  support : ∀ e, D.initial e-degree Y e≠0 → e.card=r ∧
    (e∈D.marked ∨ Robust.GoodFace D.D e ∧ e∉D.damaged)
  loads : ∀ T∈D.D,(degree Y T:ℝ)≤(γ*n)^(r-T.card)
  defects : ∀ C∈ordinary n (r-1),
    (degree (Robust.defects D.D (ordinary n r) (fun e => D.initial e-degree Y e) lam) C:ℝ) ≤
      (1+(q.choose r:ℝ))*γ*n
  uses_pivots : ∀ Q∈Y,∃ S∈D.candidates,S⊆Q

/-- A deterministic outcome has an actual legal packing in the sampled set. -/
def Packs (H : Finset (Finset (Fin n))) : Prop := ∃ Y⊆H,D.Packing Y

theorem finished_packing (hr : 1≤r) (rq : r≤q) (hg : 0<γ) (unit : γ≤1)
    (tiny : ((r+1:ℕ):ℝ)*2^r*lam*γ≤1/4) (large : max 1 (4*(lam:ℝ))≤γ*n)
    {x : Transcript n} (run : Run D x) (done : x.past=D.candidates) : D.Packing x.spent := by
  let stage := run.stage rq hg unit tiny large
  refine ⟨fun Q hQ => mem_sdiff.mpr ⟨run.feasible.1 hQ,disjoint_left.mp run.unused_original hQ⟩,
    run.feasible.2,fun _ => run.protects,?_,?_,?_,?_,?_⟩
  · intro e marked
    have past : e∈x.past := done.symm ▸ (mem_union_right _ (D.markedDamaged marked))
    simpa only [ite_eq_left past] using! run.marks marked
  · intro e pos
    obtain ⟨rank,clean|⟨marked,_⟩⟩ := run.live pos
    · exact ⟨rank,Or.inr (D.finished_support rank (done ▸ clean))⟩
    · exact ⟨rank,Or.inl marked⟩
  · intro T good
    exact stage.budget T (D.height good) (D.good_clean good run.previous)
  · intro C hC
    have rank := mem_ordinary.mp hC
    have sr : C.card+1=r := by omega
    by_cases good : C∈D.D
    · apply (Nat.cast_le.mpr (degree_mono (H':= Robust.defects D.O (ordinary n r)
         (residual (x.restrictions D) D.initial) lam) ?_ C)).trans (stage.defect_bound C sr (D.good_clean good run.previous))
      intro e he
      obtain ⟨face,clean,low⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨face,fun T part => D.sub (clean T part),low⟩
    · have zero : degree (Robust.defects D.D (ordinary n r) (fun e => D.initial e-degree x.spent e) lam) C=0 := by
        apply card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
        intro e he
        obtain ⟨bad,sub⟩ := mem_filter.mp he
        obtain ⟨face,clean,_⟩ := mem_filter.mp bad
        exact good (clean C (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => by
          rw [eq,mem_ordinary.mp face] at sr;omega⟩))
      rw [zero,Nat.cast_zero];positivity
  · intro Q hQ
    simpa only [←done] using run.spent_has_pivot hQ

theorem packing_of_pass (hr : 1≤r) (rq : r≤q) (hg : 0<γ) (unit : γ≤1)
    (tiny : ((r+1:ℕ):ℝ)*2^r*lam*γ≤1/4) (large : max 1 (4*(lam:ℝ))≤γ*n)
    {H : Finset (Finset (Fin n))} (pass : ¬D.trial.bad D.schedule D.exposed Transcript.empty H) : D.Packs H := by
  obtain ⟨x,run,done,sub⟩ := D.complete_history pass
  exact ⟨x.spent,sub,D.finished_packing hr rq hg unit tiny large run done⟩

end OrdinaryData

/-- CONDITIONAL ordinary §3 precover at every q>r≥1 and multiplicity λ≥1.
The only induction input is the specified lower-rank robust theorem. All
access is confined to the predetermined domains of pivots, and the failure
bound is uniformly O(n^(-a-ψ/4)). -/
theorem ordinary_precover {q r lam : ℕ} (hr : 1≤r) (rq : r<q) (hl : 1≤lam)
    (lower : ∀ j,1≤j → j<r → Robust.OrdinaryInput (q-j) (r-j) lam)
    {a ψ : ℝ} (ha : 0<a) (hψ : 0<ψ) :
    ∃ γ₀ C : ℝ,0<γ₀ ∧ 0<C ∧ ∀ γ : ℝ,0<γ → γ≤γ₀ → ∀ᶠ n : ℕ in atTop,
      ∀ (D : OrdinaryData q r lam n γ) (p : ℝ),0≤p → p≤1 →
      rate (q-r) n (q-r).factorial (r+a+ψ)≤p →
      Bernoulli.prob D.exposed p (fun H => ¬D.Packs H) ≤ C*Real.exp (-(a+ψ/4)*Real.log n) := by
  classical
  obtain ⟨g,C,hg,hC,steps⟩ := uniform_pivot_steps hr rq lower ha hψ
  let B := ((r+1:ℕ):ℝ)*2^r*lam
  have lamPos : 0<(lam:ℝ) := by exact_mod_cast (by omega : 0<lam)
  have bPos : 0<B := by dsimp [B];positivity
  refine ⟨min g (min 1 ((1/4:ℝ)/B)),(r+1:ℕ)*C,lt_min hg (lt_min (by norm_num) (div_pos (by norm_num) bPos)),by positivity,?_⟩
  intro γ pos small
  have inner := small.trans (min_le_right ..)
  have unit := inner.trans (min_le_left ..)
  have tiny : B*γ≤1/4 := by
    rw [mul_comm,←le_div_iff₀ bPos]
    exact inner.trans (min_le_right ..)
  obtain ⟨M,hM⟩ := exists_nat_ge (max 1 (4*(lam:ℝ))/γ)
  filter_upwards [steps γ pos (small.trans (min_le_left ..)),eventually_ge_atTop (max 1 M)] with n ready enough
  intro D p hp hp' rateBound
  have large : max 1 (4*(lam:ℝ))≤γ*n := by
    rw [mul_comm γ (n:ℝ),←div_le_iff₀ pos];exact hM.trans (by exact_mod_cast (by omega : M≤n))
  have membership (S) (hS : S∈D.schedule) : S∈D.candidates := D.schedule_finset ▸ List.mem_toFinset.mpr hS
  have valid := D.conditional hr rq pos unit tiny large ready hp hp' rateBound D.schedule Transcript.empty Run.start
    membership (by simpa [Transcript.empty] using D.schedule_nodup)
  have initial : D.trial.remaining (Transcript.empty (n:=n)).order D.exposed=D.exposed := rfl
  rw [initial] at valid
  have eff := ordinary_pivot_failures (by omega : 1≤n) D.trial D.schedule D.schedule_nodup
    (fun S hS => D.pivot_rank (membership S hS)) D.exposed Transcript.empty (p:=p) hp hp' (a+ψ/4) C hC.le (by
      convert valid using 1; funext S; ring_nf)
  apply le_trans _ eff
  apply Bernoulli.prob_mono_event hp hp'
  intro H _ no
  exact Classical.byContradiction (fun passed => no (D.packing_of_pass hr rq.le pos unit tiny large passed))

end DesignThresholds.Precover
