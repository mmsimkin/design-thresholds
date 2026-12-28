module

public import DesignThresholds.IncreasingTests
public import DesignThresholds.HistoryFibers

@[expose] public section

/-! Conditioning a product of independent bits on a collection of increasing
minimum-degree tests costs at most two per test touched by the requested bits. -/
noncomputable section
namespace DesignThresholds.Process.Arrival
open Finset Bernoulli
open scoped Classical
variable {E I : Type} [DecidableEq E] [Fintype E]

omit [Fintype E] in
private theorem nn_prob (Q : Finset E) {p : ℝ} (hp : 0≤p) (pu : p≤1) (A : Finset E→Prop) : 0≤prob Q p A :=
  sum_nonneg (fun _ _=>weight_nonneg hp pu)

private theorem product_tests (Q : Finset E) {p : ℝ} (hp : 0≤p) (pu : p≤1)
    (B : Finset E→Prop) (mon : Increasing B) (test : I→Finset E→Prop) (T : Finset I)
    (up : ∀i∈T,Increasing (test i)) (pass : ∀i∈T,1/2≤prob Q p (test i)) :
    (1/2:ℝ)^T.card*prob Q p B≤prob Q p (fun H=>B H ∧ ∀i∈T,test i H) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T fresh ih =>
    let old (H : Finset E) := B H ∧ ∀j∈T,test j H
    have prior := ih (fun j hj=>up j (mem_insert_of_mem hj)) (fun j hj=>pass j (mem_insert_of_mem hj))
    have mono : Increasing old := fun _ _ inc prev => ⟨mon inc prev.1,fun j hj=>up j (mem_insert_of_mem hj) inc (prev.2 j hj)⟩
    have next := increasing_correlation Q hp pu (test i) old (up i (mem_insert_self ..)) mono
    have eq : (fun H=>test i H ∧ old H)=(fun H=>B H ∧ ∀j∈insert i T,test j H) := by
      funext H;apply propext;simp [old,and_left_comm]
    rw [eq] at next
    rw [card_insert_of_notMem fresh,pow_succ,mul_comm ((1/2:ℝ)^T.card),mul_assoc]
    exact (mul_le_mul (pass i (mem_insert_self ..)) prior
      (mul_nonneg (by positivity) (nn_prob Q hp pu B)) ((by positivity : (0:ℝ)≤1/2).trans (pass i (mem_insert_self ..)))).trans next

theorem upper_after_tests {Q W : Finset E} (wq : W⊆Q) {p : ℝ} (hp : 0≤p) (pu : p≤1)
    (B : Finset E→Prop) (mon : Increasing B) (skip : ∀V⊆W,∀K⊆Q\W,B (V∪K)↔B K)
    (test : I→Finset E→Prop) (T : Finset I) (up : ∀i∈T,Increasing (test i))
    (pass : ∀i∈T,1/2≤prob Q p (test i)) (d : ℕ) (cost : T.card≤d*W.card) :
    prob Q p (fun H=> (B H ∧ ∀i∈T,test i H) ∧ W⊆H)≤
        prob Q p (fun H=>B H ∧ ∀i∈T,test i H)*((2:ℝ)^d*p)^W.card := by
  let all (H : Finset E) := B H ∧ ∀i∈T,test i H
  have num : prob Q p (fun H=>all H ∧ W⊆H)≤p^W.card*prob Q p B := by
    rw [←independent_inclusion wq p B skip]
    exact prob_mono_event hp pu (fun H _ h=>⟨h.2,h.1.1⟩)
  have lower := product_tests Q hp pu B mon test T up pass
  have back : prob Q p B≤(2:ℝ)^T.card*prob Q p all := by
    apply le_trans _ (mul_le_mul_of_nonneg_left lower (by positivity : 0≤(2:ℝ)^T.card))
    rw [←mul_assoc,←mul_pow];norm_num
  have costs : (2:ℝ)^T.card≤((2:ℝ)^d)^W.card := by
    rw [←pow_mul];exact pow_le_pow_right₀ (by norm_num) cost
  have b := back.trans (mul_le_mul_of_nonneg_right costs (nn_prob Q hp pu all))
  exact num.trans ((mul_le_mul_of_nonneg_left b (pow_nonneg hp _)).trans_eq (by rw [mul_pow];ring))

end DesignThresholds.Process.Arrival
