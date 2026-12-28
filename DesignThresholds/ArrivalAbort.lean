module

public import DesignThresholds.HistoryFinish
public import DesignThresholds.BandRates
public import DesignThresholds.ArrivalMarginal

@[expose] public section

/-! The final intersection with the early minimum-degree failure is
charged in the original mark law, before any history is conditioned upon. -/
noncomputable section
namespace DesignThresholds.Process.Arrival
open Finset Bulk.Product Filter
open scoped Classical
variable {V : Type} [DecidableEq V]

def abort (Q F : Finset (Finset V)) (r n lam : ℕ) (b : ℝ) (P : Rates) (x : Q→Mark) : Prop :=
  arrivalFailure F r n lam b (sampled (fun _=>coreMarks) x) (sampled (fun _=>lateMarks) x) ∨
    (∀e∈F,lam≤degree (flags Q x earlyFlag) e) ∨ ∃i,P.weight (x i)=0

theorem early_minimum (Q F : Finset (Finset V)) (lam : ℕ) (P : Rates) :
    prob (P.law Q) (fun x=>∀e∈F,lam≤degree (flags Q x earlyFlag) e) =
    Bernoulli.prob Q P.early (fun H=>∀e∈F,lam≤degree H e) := by
  let hit (_ : Q) := univ.filter (fun z : Mark=>z.2.2=.early)
  have eq (x : Q→Mark) : (sampled hit x).map (Function.Embedding.subtype _)=flags Q x earlyFlag := by
    simp [flags,observed,earlyFlag,sampled,hit]
  simpa only [eq] using physical_marginal Q (P.law Q) hit (fun _=>P.marginals.2.1) (fun H=>∀e∈F,lam≤degree H e)

theorem abort_bound (Q F : Finset (Finset V)) (r n lam : ℕ) (b : ℝ) (P : Rates) :
    prob (P.law Q) (abort Q F r n lam b P) ≤
      prob (P.law Q) (fun x=>arrivalFailure F r n lam b (sampled (fun _=>coreMarks) x) (sampled (fun _=>lateMarks) x))+
      Bernoulli.prob Q P.early (fun H=>∀e∈F,lam≤degree H e) := by
  let Z (x : Q→Mark) := ∃i,P.weight (x i)=0
  have zero : prob (P.law Q) Z=0 := by
    apply sum_eq_zero;intro x _
    by_cases z : Z x
    · rw [ite_eq_left z]
      obtain ⟨i,hi⟩ := z
      exact prod_eq_zero (mem_univ i) hi
    · exact ite_eq_right z
  apply (prob_le_add (P.law Q) _ _ _ (fun x (h : abort Q F r n lam b P x)=>h)).trans
  apply add_le_add_right
  apply (prob_le_add (P.law Q) _ Z _ (fun _ h=>h)).trans
  rw [zero,add_zero,early_minimum]

theorem ordinary_abort {q r lam : ℕ} (hr : 1≤r) (rq : r<q) (lp : 1≤lam) :
    ∃ b : ℝ,0<b ∧ b<((r:ℝ)-1/32)/4 ∧ ∀err : ℝ,0<err → ∀ᶠ n : ℕ in atTop,∀P : Rates,
      P.core=rate (q-r) n (q-r).factorial (r-1/32) → P.early=rate (q-r) n (q-r).factorial (r-1/64) →
      P.late=rate (q-r) n (q-r).factorial (r+1/32) →
      prob (P.law (ordinary n q)) (abort (ordinary n q) (ordinary n r) r n lam b P)≤err := by
  obtain ⟨b,bp,bs,events⟩ := ordinary_low_faces hr rq lam
  refine ⟨b,bp,bs,?_⟩
  intro err ep
  have one : (1:ℝ)≤r := Nat.one_le_cast.mpr hr
  obtain ⟨N,small⟩ := ordinary_minimum_lower_tail rq (1/64) (err/2) (by norm_num) (by linarith only [one]) (by positivity)
  filter_upwards [events (err/2) (by positivity),eventually_ge_atTop N] with n sep hn
  intro P core early late
  have detect := sep (P.law (ordinary n q)) (fun _=>coreMarks) (fun _=>lateMarks)
    (fun _=>P.marginals.1.trans core) (fun _=>P.marginals.2.2.trans late)
  have non : 0≤P.early := by rw [←P.marginals.2.1];exact sum_nonneg fun o _=>P.nonneg o
  obtain ⟨_,earlyCost⟩ := small n hn P.early non early.le
  have e := (Bernoulli.prob_mono_event non (P.bands.trans P.late_le)
    (fun H _ (h : ∀f∈ordinary n r,lam≤degree H f) f hf=>lp.trans (h f hf))).trans earlyCost
  exact (abort_bound ..).trans (by linarith only [detect,e])

theorem partite_abort {q r lam : ℕ} (hr : 1≤r) (rq : r<q) (lp : 1≤lam) :
    ∃ b : ℝ,0<b ∧ b<((r:ℝ)-1/32)/4 ∧ ∀err : ℝ,0<err → ∀ᶠ n : ℕ in atTop,∀P : Rates,
      P.core=rate (q-r) n 1 (r-1/32) → P.early=rate (q-r) n 1 (r-1/64) →
      P.late=rate (q-r) n 1 (r+1/32) →
      prob (P.law (partite q n q)) (abort (partite q n q) (partite q n r) r n lam b P)≤err := by
  obtain ⟨b,bp,bs,events⟩ := partite_low_faces hr rq lam
  refine ⟨b,bp,bs,?_⟩
  intro err ep
  have one : (1:ℝ)≤r := Nat.one_le_cast.mpr hr
  obtain ⟨N,small⟩ := partite_minimum_lower_tail rq (1/64) (err/2) (by norm_num) (by linarith only [one]) (by positivity)
  filter_upwards [events (err/2) (by positivity),eventually_ge_atTop N] with n sep hn
  intro P core early late
  have detect := sep (P.law (partite q n q)) (fun _=>coreMarks) (fun _=>lateMarks)
    (fun _=>P.marginals.1.trans core) (fun _=>P.marginals.2.2.trans late)
  have non : 0≤P.early := by rw [←P.marginals.2.1];exact sum_nonneg fun o _=>P.nonneg o
  obtain ⟨_,earlyCost⟩ := small n hn P.early non early.le
  have e := (Bernoulli.prob_mono_event non (P.bands.trans P.late_le)
    (fun H _ (h : ∀f∈partite q n r,lam≤degree H f) f hf=>lp.trans (h f hf))).trans earlyCost
  exact (abort_bound ..).trans (by linarith only [detect,e])

end DesignThresholds.Process.Arrival
