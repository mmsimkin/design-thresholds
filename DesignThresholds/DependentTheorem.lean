module

public import DesignThresholds.DependentOrdinaryFinish
public import DesignThresholds.DependentPartiteFinish
public import DesignThresholds.DependentPayment
public import DesignThresholds.MainTheorem

@[expose] public section

/-! Proposition 16, with all constants chosen before the physical host and the
dependent main law. Lower ranks have the same gap q-r. -/
noncomputable section
namespace DesignThresholds.Dependent
open Finset Filter ArmLists
open scoped Classical

private theorem ordinary_layers {q r lam : ℕ} (hr : 1≤r) (rq : r<q) (hl : 1≤lam) :
    Precover.OrdinaryInstallationInput q r lam := by
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r≠0)
  let s := q-(h+1)
  have sp : 0<s := by dsimp [s];omega
  have eq : h+1+s=q := by dsimp [s];omega
  simpa only [eq] using Precover.ordinary_installation h s lam sp hl

private theorem ordinary_step {q r lam : ℕ} (hr : 1≤r) (rq : r<q) (hl : 1≤lam)
    (lower : ∀j,1≤j → j<r → OrdinaryInput (q-j) (r-j) lam) : OrdinaryInput q r lam := by
  have install := ordinary_layers hr rq hl
  intro a b K τ ap bp kp tp
  obtain ⟨g,pre,bulk,gp,pp,Bp,finishAt⟩ := installed_ordinary_finish hr rq hl lower (a:=a+1) (by linarith) bp kp tp
  obtain ⟨γ,β,ζ,role,ids,M,γp,small,βp,ζp,ζγ,rn,construct⟩ := install (a+1) (by linarith) g gp
  obtain ⟨C,Cp,prices⟩ := auxiliary_parameters (s:=q-r) (by omega) ids (q.choose r) M rn Bp.le pp.le
  refine ⟨ζ,ζp,C,Cp,?_⟩
  filter_upwards [prices,construct 1 zero_lt_one,finishAt β βp γ γp small,eventually_ge_atTop (2:ℕ)] with n cost prepared solve hn
  intro O m Z host compatible Ω w U P nn legal exposed minimum
  obtain ⟨J,good⟩ := prepared O m Z host compatible
  rw [one_mul] at good
  apply pay_decomposition w U P nn (ordinary n q) (ordinary n r) Z m
    (fun layers=>Nonempty (Precover.Installed q r n ζ γ β O m Z layers))
    (bd:=fun t=>t.powersetCard r) (J:=J.experiment) (roles:=J.roles)
    J.legalRoles J.legalArms (fun t ht=>by rw [card_powersetCard,mem_ordinary.mp ht]) hn cost good
  intro layers ready
  exact solve ζ ζγ O m Z layers host compatible ready w U P nn legal exposed minimum

private theorem partite_step {q r lam : ℕ} (hr : 1≤r) (rq : r<q) (hl : 1≤lam)
    (lower : ∀j,1≤j → j<r → PartiteInput (q-j) (r-j) lam) : PartiteInput q r lam := by
  have install := Precover.Partite.partite_installation hr rq hl
  intro a b K τ ap bp kp tp
  obtain ⟨g,pre,bulk,gp,pp,Bp,finishAt⟩ := installed_partite_finish hr rq hl lower (a:=a+1) (by linarith) bp kp tp
  obtain ⟨γ,β,ζ,role,Bstar,ids,M,γp,small,βp,ζp,ζγ,rn,Bn,construct⟩ := install (a+1) (by linarith) g gp
  obtain ⟨C,Cp,prices⟩ := auxiliary_parameters (s:=q-r) (by omega) ids (q.choose r) M rn Bp.le pp.le
  refine ⟨ζ,ζp,C,Cp,?_⟩
  filter_upwards [prices,construct 1 zero_lt_one,finishAt β Bstar βp Bn γ γp small,eventually_ge_atTop (2:ℕ)] with n cost prepared solve hn
  intro O m Z host compatible Ω w U P nn legal exposed minimum
  obtain ⟨J,good⟩ := prepared O m Z host compatible
  rw [one_mul] at good
  apply pay_decomposition w U P nn (partite q n q) (partite q n r) Z m
    (fun layers=>Nonempty (Precover.Partite.Installed q r n ζ γ β Bstar O m Z layers))
    (bd:=fun t=>t.powersetCard r) (J:=J.experiment) (roles:=J.roles)
    J.legalRoles J.legalArms (fun t ht=>by rw [card_powersetCard,(mem_partite.mp ht).1]) hn cost good
  intro layers ready
  exact solve ζ ζγ O m Z layers host compatible ready w U P nn legal exposed minimum

/-- Induct along the diagonal of constant q-r. Positive ranks are the
only possible recursive calls, including for the base case r=1. -/
private theorem rank_induction (G : ℕ→ℕ→Prop)
    (step : ∀q r,1≤r → r<q → (∀j,1≤j → j<r → G (q-j) (r-j)) → G q r)
    {q r : ℕ} (hr : 1≤r) (rq : r<q) : G q r := by
  induction r using Nat.strong_induction_on generalizing q with
  | ind r ih =>
    apply step q r hr rq
    intro j positive smaller
    exact ih (r-j) (by omega) (by omega) (by omega)

theorem ordinary_input {q r lam : ℕ} (hr : 1≤r) (rq : r<q) (hl : 1≤lam) :
    OrdinaryInput q r lam :=
  rank_induction (fun Q R=>OrdinaryInput Q R lam) (fun _ _ pos lt=>ordinary_step pos lt hl) hr rq

theorem partite_input {q r lam : ℕ} (hr : 1≤r) (rq : r<q) (hl : 1≤lam) :
    PartiteInput q r lam :=
  rank_induction (fun Q R=>PartiteInput Q R lam) (fun _ _ pos lt=>partite_step pos lt hl) hr rq

end DesignThresholds.Dependent
