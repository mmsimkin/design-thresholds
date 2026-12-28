module

public import DesignThresholds.StarConditioning

@[expose] public section

/-! Upper inclusion moments for a core restricted to a fixed domain after
conditioning on every nonlow star. All bits outside the domain are zero. -/
noncomputable section
namespace DesignThresholds.Process.Arrival
open Finset Bernoulli
open scoped Classical
variable {E I : Type} [DecidableEq E] [Fintype E]

def configs (D : Finset E) (F : Finset I) (S : I→Finset E) (k : I→ℕ) :=
  D.powerset.filter (enough F S k)

omit [Fintype E] in
private theorem fiber_prob (D R V : Finset E) (F : Finset I) (S : I→Finset E) (k : I→ℕ) (p : ℝ)
    (A : Finset E→Prop) :
    Dependent.mass (fun H=>weight D H p) ((Dependent.fiber (configs D F S k) id R V).filter A)=
      prob D p (fun H=>H∩(R∩D)=V ∧ enough F S k H ∧ A H) := by
  unfold Dependent.mass prob
  congr 1
  ext H
  simp only [mem_filter,mem_powerset,Dependent.fiber,configs,id_eq]
  by_cases sub : H⊆D
  · have eq : H∩(R∩D)=H∩R := by rw [inter_left_comm,inter_eq_left.mpr sub,inter_comm]
    simp only [sub,eq,true_and];tauto
  · simp [sub]

theorem core_exposure (D Q : Finset E) (F : Finset I) (S : I→Finset E) (k : I→ℕ)
    (stars : Finset (Finset E)) (budget : ℝ) {p : ℝ} (hp : 0≤p) (pu : p≤1) (d : ℕ)
    (width : ∀x∈D,(F.filter (fun i=>x∈S i)).card≤d)
    (half : ∀ R⊆Q,Dependent.Admissible stars budget R → ∀i∈F,¬S i⊆R →
      1/2≤prob (D\R) p (fun K=>k i≤(S i∩K).card)) :
    Dependent.Exposure (fun H=>weight D H p) (configs D F S k) id Q stars budget ((2:ℝ)^d*p) := by
  intro R rq allowed V vr W fresh
  let U := Dependent.fiber (configs D F S k) id R V
  have inside (H) (hh : H∈U) : H⊆D := mem_powerset.mp (mem_filter.mp (mem_filter.mp hh).1).1
  have non : 0≤Dependent.mass (fun H=>weight D H p) U :=
    Dependent.mass_nonneg (fun _ _=>weight_nonneg hp pu)
  have zero (miss : ∀ H∈U,¬W⊆H) : U.filter (fun H=>W⊆id H)=∅ :=
    eq_empty_iff_forall_notMem.mpr (fun H hh=>miss H (mem_filter.mp hh).1 (mem_filter.mp hh).2)
  by_cases subV : V⊆D
  · by_cases subW : W⊆D
    · have rsub : R∩D⊆D := inter_subset_right
      have vsub : V⊆R∩D := subset_inter vr subV
      have free : W⊆D\(R∩D) := fun x hx=>mem_sdiff.mpr ⟨subW hx,fun m=>(mem_sdiff.mp (fresh hx)).2 (mem_inter.mp m).1⟩
      have same : D\(R∩D)=D\R := by ext x;simp
      have tests (i) (hi : i∈touched F S W) :
          1/2≤prob (D\(R∩D)) p (fun K=>k i≤(S i∩(V∪K)).card) := by
        rw [same]
        obtain ⟨x,sx,wx⟩ := not_disjoint_iff.mp (mem_filter.mp hi).2
        apply (half R rq allowed i (mem_filter.mp hi).1 (fun bad=>(mem_sdiff.mp (fresh wx)).2 (bad sx))).trans
        apply prob_mono_event hp pu
        exact fun H _ pass=>pass.trans (card_le_card (fun y hy=>mem_inter.mpr ⟨(mem_inter.mp hy).1,mem_union_right _ (mem_inter.mp hy).2⟩))
      have price := star_history rsub vsub free hp pu F S k tests d (fun x hx=>width x (subW hx))
      have den := fiber_prob D R V F S k p (fun _=>True)
      simp only [filter_true,and_true] at den
      have rhs := (fiber_prob D R V F S k p (W⊆·)).le.trans (price.trans_eq (congrArg (fun x=>x*((2:ℝ)^d*p)^W.card) den.symm))
      apply le_trans _ rhs
      apply le_of_eq
      apply congrArg (Dependent.mass (fun H=>weight D H p))
      ext H
      simp
    · rw [show (Dependent.fiber (configs D F S k) id R V).filter (fun x=>W⊆id x)=∅ from
        zero (fun H hh sub=>subW (sub.trans (inside H hh)))]
      exact (by simp [Dependent.mass] : Dependent.mass (fun H=>weight D H p) ∅=0).le.trans (mul_nonneg non (by positivity))
  · rw [show (Dependent.fiber (configs D F S k) id R V).filter (fun x=>W⊆id x)=∅ from zero (fun H hh _=>by
      have eq : H∩R=V := (mem_filter.mp hh).2
      exact subV (eq ▸ inter_subset_left.trans (inside H hh)))]
    exact (by simp [Dependent.mass] : Dependent.mass (fun H=>weight D H p) ∅=0).le.trans (mul_nonneg non (by positivity))

end DesignThresholds.Process.Arrival
