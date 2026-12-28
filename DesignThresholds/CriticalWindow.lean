module

public import DesignThresholds.WindowProbability

@[expose] public section

/-! Unconditional limiting probabilities for the minimum physical degree
at every additive point of the ordinary and partite critical windows. -/
noncomputable section
namespace DesignThresholds.Process
open Finset Filter Bernoulli
open scoped Topology Classical

theorem min_degree_inter {V : Type} [DecidableEq V] (Q F : Finset (Finset V)) (p : ℝ) (lam : ℕ) :
    prob Q p (fun H=>∀e∈F,lam≤(H∩star Q e).card) = prob Q p (fun H=>∀e∈F,lam≤degree H e) := by
  apply prob_congr;intro H hH
  apply forall₂_congr;intro e _
  have eq : H∩star Q e=H.filter (e⊆·) := by
    ext t;simp only [mem_inter,star,mem_filter]
    exact ⟨fun h=>⟨h.1,h.2.2⟩,fun h=>⟨h.1,hH h.1,h.2⟩⟩
  rw [eq,degree]

theorem ordinary_degree_window {q r lam : ℕ} (hr : 1≤r) (rq : r<q) (lp : 1≤lam) (x : ℝ) :
    Tendsto (fun n=>prob (ordinary n q) (windowRate (q-r) r (lam-1) (q-r).factorial x n)
      (fun H=>∀e∈ordinary n r,lam≤degree H e)) atTop
      (𝓝 (Real.exp (-(1/(r.factorial:ℝ)* (r^(lam-1)/(lam-1).factorial)*Real.exp (-x))))) := by
  let s := q-r
  let k := lam-1
  let D (n : ℕ) := (n-r).choose s
  have rs : r+s=q := by dsimp [s];omega
  have accuracy : ∀ᶠ n : ℕ in atTop,
      (n:ℝ)^s-((r+s:ℕ):ℝ)*s*(n:ℝ)^(s-1)≤s.factorial*D n ∧ s.factorial*D n≤(n:ℝ)^s :=
    (eventually_ge_atTop (r+s)).mono fun n hn=>binomial_star_accuracy hn
  have limit := window_probability hr (s:=s) (by dsimp [s];omega) k (s.factorial:ℝ) x (1/(r.factorial:ℝ))
    (((r+s:ℕ):ℝ)*s) (by positivity) (by positivity) (fun n=>ordinary n q) (fun n=>ordinary n r)
    (fun n e=>star (ordinary n q) e) D (fun n i _=>filter_subset ..)
    (fun n i h=>by rw [card_ordinary_star _ (by rw [mem_ordinary.mp h];omega),mem_ordinary.mp h])
    (fun n i hi e he ne=>by rw [star_inter];exact ordinary_codegree_le hi he ne rq)
    (ordinary_faces_limit r) (accuracy.mono fun _ h=>h.1) (accuracy.mono fun _ h=>h.2)
  have probEq (n) := min_degree_inter (ordinary n q) (ordinary n r) (windowRate s r k s.factorial x n) (k+1)
  rw [show k+1=lam by dsimp [k];omega] at limit probEq
  simp_rw [probEq] at limit
  convert limit using 2
  congr 1
  dsimp [k];ring

theorem partite_degree_window {q r lam : ℕ} (hr : 1≤r) (rq : r<q) (lp : 1≤lam) (x : ℝ) :
    Tendsto (fun n=>prob (partite q n q) (windowRate (q-r) r (lam-1) 1 x n)
      (fun H=>∀e∈partite q n r,lam≤degree H e)) atTop
      (𝓝 (Real.exp (-((q.choose r:ℝ)*(r^(lam-1)/(lam-1).factorial)*Real.exp (-x))))) := by
  let s := q-r
  let k := lam-1
  have limit := window_probability hr (s:=s) (by dsimp [s];omega) k 1 x (q.choose r:ℝ) 0
    zero_lt_one (Nat.cast_pos.mpr (Nat.choose_pos rq.le)) (fun n=>partite q n q) (fun n=>partite q n r)
    (fun n e=>star (partite q n q) e) (fun n=>n^s) (fun n i _=>filter_subset ..)
    (fun n i hi=>card_partite_face_star hi) (fun n i hi e he ne=>card_partite_codegree_le hi he ne)
    (partite_faces_limit q r) (Eventually.of_forall fun n=>by simp) (Eventually.of_forall fun n=>by simp)
  have probEq (n) := min_degree_inter (partite q n q) (partite q n r) (windowRate s r k 1 x n) (k+1)
  rw [show k+1=lam by dsimp [k];omega] at limit probEq
  simp_rw [probEq] at limit
  convert limit using 2
  congr 1
  dsimp [k];ring

end DesignThresholds.Process
