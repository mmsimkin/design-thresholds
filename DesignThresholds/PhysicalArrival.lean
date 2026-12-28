module

public import DesignThresholds.ArrivalLevels

@[expose] public section

/-! Appendix B's bounds use the ordinary order and the part size
respectively. The size of a block star is the number of physical blocks. -/
noncomputable section
namespace DesignThresholds.Process
open Finset Bulk.Product Filter
open scoped Classical

theorem ordinary_arrival_events {q r : ℕ} (hr : 1≤r) (rq : r<q) (lam : ℕ) :
    ∃ b : ℝ, 0<b ∧ b<((r:ℝ)-1/32)/4 ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {Ω : ordinary n q→Type} [∀i,Fintype (Ω i)] (L : Law Ω) (core late : ∀i,Finset (Ω i)),
      (∀i,∑o∈core i,L.p i o=rate (q-r) n (q-r).factorial (r-1/32)) →
      (∀i,∑o∈late i,L.p i o=rate (q-r) n (q-r).factorial (r+1/32)) →
      ArrivalEvents (F:=ordinary n r) L core late r (q-r) (q.choose r) ((n-r).choose (q-r)) n lam (q-r).factorial b := by
  let s := q-r
  have rs : r+s=q := by dsimp [s];omega
  obtain ⟨b,hb,small,works⟩ := host_arrival_events (s:=s) hr (by dsimp [s];omega)
    (q.choose r) lam (s.factorial:ℝ) ((r+s:ℕ)*s) (by positivity)
  refine ⟨b,hb,small,?_⟩
  filter_upwards [works,eventually_ge_atTop q] with n work hn
  have accuracy := binomial_star_accuracy (r:=r) (s:=s) (by simpa [rs] using hn)
  intro Ω _ L core late early endLaw
  exact work _ accuracy.1 accuracy.2 (ordinary_star_host rq n) L core late early endLaw

theorem partite_arrival_events {q r : ℕ} (hr : 1≤r) (rq : r<q) (lam : ℕ) :
    ∃ b : ℝ, 0<b ∧ b<((r:ℝ)-1/32)/4 ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {Ω : partite q n q→Type} [∀i,Fintype (Ω i)] (L : Law Ω) (core late : ∀i,Finset (Ω i)),
      (∀i,∑o∈core i,L.p i o=rate (q-r) n 1 (r-1/32)) →
      (∀i,∑o∈late i,L.p i o=rate (q-r) n 1 (r+1/32)) →
      ArrivalEvents (F:=partite q n r) L core late r (q-r) (q.choose r) (n^(q-r)) n lam 1 b := by
  obtain ⟨b,hb,small,works⟩ := host_arrival_events (s:=q-r) hr (by omega) (q.choose r) lam 1 0 zero_lt_one
  refine ⟨b,hb,small,?_⟩
  filter_upwards [works] with n work
  intro Ω _ L core late early endLaw
  exact work _ (by simp) (by simp) (partite_star_host n) L core late early endLaw

end DesignThresholds.Process
