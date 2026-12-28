module

public import DesignThresholds.CriticalWindow

@[expose] public section

/-! The number of physically deficient faces in each critical window
converges to the Poisson law, at every fixed nonnegative integer. -/
noncomputable section
namespace DesignThresholds.Process
open Finset Filter Bernoulli
open scoped Topology Classical

private theorem degree_count_window {V : ℕ→Type} [∀n,DecidableEq (V n)] {r s : ℕ}
    (hr : 1≤r) (hs : 1≤s) (k t d : ℕ) (c x a A : ℝ) (cp : 0<c) (ap : 0<a)
    (Q F : (n : ℕ)→Finset (Finset (V n))) (D : ℕ→ℕ)
    (host : ∀n,StarHost (Q n) (F n) r d (D n) (n^(s-1)))
    (shape : ∀n,∀e∈F n,e.card=r)
    (count : Tendsto (fun n : ℕ=>((F n).card:ℝ)/(n:ℝ)^r) atTop (𝓝 a))
    (lower : ∀ᶠ n : ℕ in atTop,(n:ℝ)^s-A*(n:ℝ)^(s-1)≤c*D n)
    (upper : ∀ᶠ n : ℕ in atTop,c*D n≤(n:ℝ)^s) :
    let μ := a*(Real.exp (-x)*r^k/k.factorial)
    Tendsto (fun n=>prob (Q n) (windowRate s r k c x n) (fun H=>((F n).filter (fun e=>degree H e<k+1)).card=t))
      atTop (𝓝 (μ^t/t.factorial*Real.exp (-μ))) := by
  have scale := window_scale hr hs k c x A cp D lower upper
  have moments := window_joint_moment hr hs k c x a A cp ap Q F (fun n=>star (Q n)) D (fun _ _ _=>filter_subset ..)
    (fun n i hi=>(block_star_card (Q n) i (shape n i hi)).symm.trans ((host n).degree i hi))
    (fun n i hi j hj ne=>by rw [←block_pair_card (Q n) i j (shape n i hi) (shape n j hj)];exact (host n).codegree i hi j hj ne)
    count lower upper
  apply (poisson_count Q F _ _ _ (scale.nonnegative.and (scale.rate_zero.eventually_le_const zero_lt_one)) moments t).congr
  intro n
  apply prob_congr;intro H sub
  have eq (i : Finset (V n)) : H∩star (Q n) i=H.filter (i⊆·) := by
    ext v
    simp only [mem_inter,star,mem_filter]
    exact ⟨fun h=>⟨h.1,h.2.2⟩,fun h=>⟨h.1,sub h.1,h.2⟩⟩
  simp_rw [eq,degree]
  rfl

theorem ordinary_deficient_count {q r lam : ℕ} (hr : 1≤r) (rq : r<q) (lp : 1≤lam) (x : ℝ) (t : ℕ) :
    let μ := (1/(r.factorial:ℝ))*(Real.exp (-x)*(r:ℝ)^(lam-1)/(lam-1).factorial)
    Tendsto (fun n=>prob (ordinary n q) (windowRate (q-r) r (lam-1) (q-r).factorial x n)
      (fun H=>((ordinary n r).filter (fun e=>degree H e<lam)).card=t))
      atTop (𝓝 (μ^t/t.factorial*Real.exp (-μ))) := by
  let s := q-r
  have accuracy : ∀ᶠ n : ℕ in atTop,
      (n:ℝ)^s-((r+s:ℕ):ℝ)*s*(n:ℝ)^(s-1)≤s.factorial*((n-r).choose s:ℝ) ∧
      s.factorial*((n-r).choose s:ℝ)≤(n:ℝ)^s :=
    (eventually_ge_atTop (r+s)).mono fun n hn=>binomial_star_accuracy hn
  simpa only [show lam-1+1=lam by omega] using
    degree_count_window (s:=s) hr (by dsimp [s];omega) (lam-1) t (q.choose r) s.factorial x (1/(r.factorial:ℝ))
      (((r+s:ℕ):ℝ)*s) (by positivity) (by positivity) (fun n=>ordinary n q) (fun n=>ordinary n r)
      (fun n=>(n-r).choose s) (ordinary_star_host rq) (fun _ _ hf=>mem_ordinary.mp hf)
      (ordinary_faces_limit r) (accuracy.mono fun _ h=>h.1) (accuracy.mono fun _ h=>h.2)

theorem partite_deficient_count {q r lam : ℕ} (hr : 1≤r) (rq : r<q) (lp : 1≤lam) (x : ℝ) (t : ℕ) :
    let μ := (q.choose r:ℝ)*(Real.exp (-x)*(r:ℝ)^(lam-1)/(lam-1).factorial)
    Tendsto (fun n=>prob (partite q n q) (windowRate (q-r) r (lam-1) 1 x n)
      (fun H=>((partite q n r).filter (fun e=>degree H e<lam)).card=t))
      atTop (𝓝 (μ^t/t.factorial*Real.exp (-μ))) := by
  let s := q-r
  simpa only [show lam-1+1=lam by omega] using
    degree_count_window (s:=s) hr (by dsimp [s];omega) (lam-1) t (q.choose r) 1 x (q.choose r:ℝ) 0
      zero_lt_one (Nat.cast_pos.mpr (Nat.choose_pos rq.le)) (fun n=>partite q n q) (fun n=>partite q n r)
      (fun n=>n^s) partite_star_host (fun _ _ hf=>(mem_partite.mp hf).1)
      (partite_faces_limit q r) (Eventually.of_forall fun n=>by simp) (Eventually.of_forall fun n=>by simp)

end DesignThresholds.Process
