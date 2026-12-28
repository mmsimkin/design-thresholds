module

public import DesignThresholds.ArrivalHighProbability

@[expose] public section

/-! The preparation of the low faces works with high probability in the
two physical models for the same core and late samples. -/
noncomputable section
namespace DesignThresholds.Process
open Finset Bulk.Product Filter
open scoped Classical

theorem ordinary_low_faces {q r : ℕ} (hr : 1≤r) (rq : r<q) (lam : ℕ) :
    ∃ b : ℝ,0<b ∧ b<((r:ℝ)-1/32)/4 ∧ ∀ err : ℝ,0<err → ∀ᶠ n : ℕ in atTop,
    ∀ {Ω : ordinary n q→Type} [∀i,Fintype (Ω i)] (L : Law Ω) (core late : ∀i,Finset (Ω i)),
      (∀i,∑o∈core i,L.p i o=rate (q-r) n (q-r).factorial (r-1/32)) →
      (∀i,∑o∈late i,L.p i o=rate (q-r) n (q-r).factorial (r+1/32)) →
      prob L (fun x=>arrivalFailure (ordinary n r) r n lam b (sampled core x) (sampled late x))≤err := by
  obtain ⟨b,hb,small,works⟩ := ordinary_arrival_events hr rq lam
  refine ⟨b,hb,small,?_⟩
  intro err hp
  filter_upwards [works,arrival_error (s:=q-r) hr (by omega) (q.choose r) (q-r).factorial 1
    (by positivity) zero_le_one err hp,eventually_ge_atTop q] with n events h hn
  intro Ω _ L core late early endLaw
  have ub := (binomial_star_accuracy (r:=r) (s:=q-r) (by omega : r+(q-r)≤n)).2
  apply h _ ub (F:=ordinary n r) _ L core late b lam (events L core late early endLaw)
  rw [one_mul,card_ordinary];exact_mod_cast Nat.choose_le_pow n r

theorem partite_low_faces {q r : ℕ} (hr : 1≤r) (rq : r<q) (lam : ℕ) :
    ∃ b : ℝ,0<b ∧ b<((r:ℝ)-1/32)/4 ∧ ∀ err : ℝ,0<err → ∀ᶠ n : ℕ in atTop,
    ∀ {Ω : partite q n q→Type} [∀i,Fintype (Ω i)] (L : Law Ω) (core late : ∀i,Finset (Ω i)),
      (∀i,∑o∈core i,L.p i o=rate (q-r) n 1 (r-1/32)) →
      (∀i,∑o∈late i,L.p i o=rate (q-r) n 1 (r+1/32)) →
      prob L (fun x=>arrivalFailure (partite q n r) r n lam b (sampled core x) (sampled late x))≤err := by
  obtain ⟨b,hb,small,works⟩ := partite_arrival_events hr rq lam
  refine ⟨b,hb,small,?_⟩
  intro err hp
  filter_upwards [works,arrival_error (s:=q-r) hr (by omega) (q.choose r) 1 (q.choose r)
    zero_lt_one (by positivity) err hp] with n events h
  intro Ω _ L core late early endLaw
  exact h _ (by simp) (by simp [card_partite]) L core late b lam (events L core late early endLaw)

end DesignThresholds.Process
