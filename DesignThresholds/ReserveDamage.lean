module

public import DesignThresholds.Damage
public import DesignThresholds.ReserveDiscrepancy

@[expose] public section

/-! The same reserve sample controls every historical pair of positional tests in Lemma 10. -/
noncomputable section
namespace DesignThresholds.Pattern

variable {P V : Type*} [Fintype P] [Fintype V] [DecidableEq V]

/-- Assignments satisfying the reserve requirements in the actual set of sampled faces H. -/
def sampledWords (A : Finset (P → V)) (pattern : Finset (Finset P)) (H : Finset (Finset V)) :=
  A.filter (fun w => requirements pattern w ⊆ H)

/-- Test families are evaluated on the restrictions of the assignment to the named positions. -/
def positionalWords (A : Finset (P → V)) (S T : Finset P)
    (X : Finset (S → V)) (Y : Finset (T → V)) :=
  A.filter (fun w => (fun i : S => w i) ∈ X ∧ (fun i : T => w i) ∈ Y)

omit [Fintype V] in
/-- On the simultaneous success event the X and Y here may be chosen after seeing H. -/
theorem positional_upper (A : Finset (P → V)) (pattern : Finset (Finset P)) (H : Finset (Finset V))
    {r : ℕ} {p error : ℝ}
    (good : ¬ ∃ S : Finset P, S.card < r ∧ ∃ T : Finset P, T.card < r ∧
      twoTestFailure A pattern S T p error H)
    (S T : Finset P) (hS : S.card < r) (hT : T.card < r)
    (X : Finset (S → V)) (Y : Finset (T → V)) :
    (((positionalWords A S T X Y ∩ sampledWords A pattern H).card):ℝ) ≤
      p^pattern.card*(positionalWords A S T X Y).card + error := by
  let tested := positionalWords A S T X Y
  have eq : tested ∩ sampledWords A pattern H =
      tested.filter (fun w => requirements pattern w ⊆ H) := by
    ext w
    simp [tested,positionalWords,sampledWords,and_assoc, and_left_comm]
  have dev : |(count tested (requirements pattern) H:ℝ)-p^pattern.card*tested.card| < error :=
    lt_of_not_ge (fun bad => good ⟨S,hS,T,hT,X,Y,bad⟩)
  change ((tested ∩ sampledWords A pattern H).card:ℝ) ≤ _
  rw [eq]
  change (count tested (requirements pattern) H:ℝ) ≤ p^pattern.card*tested.card+error
  linarith only [le_abs_self ((count tested (requirements pattern) H:ℝ)-p^pattern.card*tested.card),dev]

/-- A ridge test and a hole test on the underlying unordered vertex sets. -/
def ridgeHoleWords (A : Finset (P → V)) (S T : Finset P) (L holes : Finset (Finset V)) :=
  A.filter (fun w => S.image w ∈ L ∧ T.image w ∈ holes)

omit [Fintype P] [Fintype V] in
private theorem restriction_image (S : Finset P) (w : P → V) :
    Finset.univ.image (fun i : S => w i) = S.image w := by
  ext v
  simp

/-- The two unordered membership tests in the damage charge are special cases of
Lemma 9's tests on named positions, even when their families depend on the sample. -/
theorem ridge_hole_upper (A : Finset (P → V)) (pattern : Finset (Finset P)) (H : Finset (Finset V))
    {r : ℕ} {p error : ℝ}
    (good : ¬ ∃ S : Finset P, S.card < r ∧ ∃ T : Finset P, T.card < r ∧
      twoTestFailure A pattern S T p error H)
    (S T : Finset P) (hS : S.card < r) (hT : T.card < r) (L holes : Finset (Finset V)) :
    (((ridgeHoleWords A S T L holes ∩ sampledWords A pattern H).card):ℝ) ≤
      p^pattern.card*(ridgeHoleWords A S T L holes).card + error := by
  classical
  let X := Finset.univ.filter (fun x : S → V => Finset.univ.image x ∈ L)
  let Y := Finset.univ.filter (fun x : T → V => Finset.univ.image x ∈ holes)
  have eq : positionalWords A S T X Y = ridgeHoleWords A S T L holes := by
    ext w
    simp only [positionalWords,ridgeHoleWords,X,Y,Finset.mem_filter,Finset.mem_univ,true_and,restriction_image]
  simpa only [eq] using positional_upper A pattern H good S T hS hT X Y

end DesignThresholds.Pattern

namespace DesignThresholds.Damage
open Pattern

variable {P V I E : Type*} [Fintype P] [Fintype V] [DecidableEq V] [DecidableEq E]

/-- Lemma 9's success event supplies the sample inequality in the finite damage charge.
The remaining inputs concern the actual deletion history and its coordinate reordering:
many damaged roots and losses, a lost-word witness in the physical reserve, an injective
reordering with the witness vertex last, and the recorded hole degrees at attained partial faces. -/
theorem finite_damage_on_reserve (A : Finset (P → V)) (pattern : Finset (Finset P))
    (H : Finset (Finset V)) {k u : ℕ} {p n κ η ambient error : ℝ}
    (good : ¬ ∃ S : Finset P, S.card < k+1 ∧ ∃ T : Finset P, T.card < k+1 ∧
      twoTestFailure A pattern S T p error H)
    (L : Finset (Finset V)) (bad : Finset V → Finset E)
    (pairs : Finset (Finset V × (P → V))) (root : (P → V) → E) (positions : Finset I)
    (S T : I → Finset P) (holes : I → Finset (Finset V))
    (coords : I → (P → V) → (Fin k → V) × (Fin u → V) × V)
    (rest : I → (Fin k → V) → (Fin u → V) → Finset V)
    (hp : 0 ≤ p) (hn : 0 ≤ n) (hκ : 0 ≤ κ) (hV : (Fintype.card V:ℝ) ≤ ambient*n)
    (rank : ∀ R ∈ L, R.card = k) (arities : ∀ t ∈ positions, (S t).card ≤ k ∧ (T t).card ≤ k)
    (manyRoots : ∀ R ∈ L, η*n ≤ ((bad R).card:ℝ))
    (manyLosses : ∀ R ∈ L, ∀ e ∈ bad R, p^pattern.card*n^u/4 ≤
      ((pairs.filter (fun x => x.1 = R ∧ root x.2 = e)).card:ℝ))
    (witness : ∀ x ∈ pairs, x.2 ∈ A ∧ requirements pattern x.2 ⊆ H ∧
      ∃ t ∈ positions, x.1 = (S t).image x.2 ∧ x.1 ∈ L ∧ (T t).image x.2 ∈ holes t)
    (injective : ∀ t ∈ positions, Set.InjOn (coords t) (ridgeHoleWords A (S t) (T t) L (holes t)))
    (reproject : ∀ t ∈ positions, ∀ w ∈ ridgeHoleWords A (S t) (T t) L (holes t),
      let z := coords t w
      let C := rest t z.1 z.2.1
      Finset.univ.image z.1 = (S t).image w ∧ z.2.2 ∉ C ∧ insert z.2.2 C = (T t).image w)
    (holeDegree : ∀ t ∈ positions, ∀ w ∈ ridgeHoleWords A (S t) (T t) L (holes t),
      let z := coords t w
      ((holes t).filter (rest t z.1 z.2.1 ⊆ ·)).card ≤ (2*κ*n : ℝ)) :
    (η/4 - 2*κ*positions.card*(k:ℝ)^k*ambient^u) * p^pattern.card * n^(u+1) * L.card ≤
      positions.card*error := by
  apply finite_damage L bad pairs root positions (fun t => ridgeHoleWords A (S t) (T t) L (holes t))
    (sampledWords A pattern H) holes coords rest (pow_nonneg hp _) hn hκ hV rank manyRoots manyLosses
  · intro x hx
    obtain ⟨inA,inH,t,ht,eq,hr,hh⟩ := witness x hx
    have ht' : x.2 ∈ ridgeHoleWords A (S t) (T t) L (holes t) :=
      Finset.mem_filter.mpr ⟨inA,eq ▸ hr,hh⟩
    exact ⟨t, ht, eq.trans (reproject t ht x.2 ht').1.symm,
      Finset.mem_inter.mpr ⟨ht',Finset.mem_filter.mpr ⟨inA,inH⟩⟩⟩
  · exact injective
  · intro t ht w hw
    obtain ⟨_,ridge,hole⟩ := Finset.mem_filter.mp hw
    obtain ⟨eq,fresh,face⟩ := reproject t ht w hw
    exact ⟨eq.symm ▸ ridge, fresh, face.symm ▸ hole, holeDegree t ht w hw⟩
  · intro t ht
    exact ridge_hole_upper A pattern H good _ _ (Nat.lt_succ_of_le (arities t ht).1)
      (Nat.lt_succ_of_le (arities t ht).2) L (holes t)

end DesignThresholds.Damage

namespace DesignThresholds.ReservePattern
open Pattern

/-- On the physical reserve pattern, one initial draw gives the upper counts used by
every subsequent pair of historical ridge and hole lists. The density is exactly the
same p^l as in the lower bound on witnessed losses, with l=d(d−1). -/
theorem history_tests_on_reserve {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (root : Finset (Fin q)) (r : ℕ) (hr : root.card = r)
    (Q : Finset (Finset V)) (A : Finset (↥(domain root r) → V))
    {n : ℕ} {p c : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (discrepancy : Discrepancy root r Q A n p c) :
    let m := r+(q-r)*q.choose r
    let l := q.choose r*(q.choose r-1)
    Bernoulli.prob Q p (fun H => ¬ ∀ S T : Finset ↥(domain root r), S.card < r → T.card < r →
      ∀ L holes : Finset (Finset V), let tested := ridgeHoleWords A S T L holes
        ((tested ∩ sampledWords A (testsShape root r) H).card:ℝ) ≤
          p^l*tested.card+(n:ℝ)^((m:ℝ)-1/4)) ≤ Real.exp (-c*(n:ℝ)^((r:ℝ)-1/2)) := by
  classical
  intro m l
  let z := (n:ℝ)^((m:ℝ)-1/4)
  let failure (H : Finset (Finset V)) := ∃ S : Finset ↥(domain root r), S.card < r ∧
    ∃ T : Finset ↥(domain root r), T.card < r ∧ twoTestFailure A (testsShape root r) S T p z H
  have tail : Bernoulli.prob Q p failure ≤ Real.exp (-c*(n:ℝ)^((r:ℝ)-1/2)) := discrepancy
  apply le_trans _ tail
  simp_rw [← Bernoulli.expect_indicator]
  apply Bernoulli.expect_mono Q hp hp'
  intro H _
  by_cases hf : failure H
  · rw [ite_eq_left hf]
    split_ifs <;> norm_num
  · have allTests (S T : Finset ↥(domain root r)) (hs : S.card < r) (ht : T.card < r)
        (L holes : Finset (Finset V)) := ridge_hole_upper A (testsShape root r) H hf S T hs ht L holes
    simp only [testsShape_card root r hr] at allTests
    rw [ite_eq_right hf, ite_eq_right (not_not_intro allTests)]

end DesignThresholds.ReservePattern
