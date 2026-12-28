module

public import DesignThresholds.InstalledComparison
public import DesignThresholds.RobustReduction

@[expose] public section

/-! The exact remaining random preparation input for the ordinary theorem.
The rank induction, four-source rate budget, and reduction to OrdinarySharp
are internal. -/
noncomputable section
open scoped Classical
open Filter
namespace DesignThresholds.Precover
open Finset ArmLists

/-- One finite family of role coordinates and arm incidences, fixed before
any of their Bernoulli indicators are drawn. -/
structure OrdinarySources (q r n b : ℕ) where
  Options : Type
  States : Type
  experiment : Installation (Finset (Fin n)) (Finset (Fin n)) Options States
  roles : Finset (Fin b×Finset (Fin n))
  legalRoles : ∀ i∈roles,i.2∈ordinary n q
  legalArms : ∀ i∈experiment.host,i.1∈i.2.powersetCard r ∧ i.2∈ordinary n q

/-- The open installation estimate: for the original robust input, some
physical source family produces all the deterministic §8 ingredients, with
the required probability. This statement neither supplies a decomposition
of the target demand nor makes an assumption on the final main sample. -/
def OrdinaryInstallationInput (q r lam : ℕ) : Prop :=
  ∀ a : ℝ,0<a → ∀ γ₀ : ℝ,0<γ₀ →
  ∃ γ β ζ C₀ : ℝ,∃ b M : ℕ,0<γ ∧ γ≤γ₀ ∧ 0<β ∧ 0<ζ ∧ ζ≤γ ∧ 0≤C₀ ∧
    ∀ ε : ℝ,0<ε → ∀ᶠ n : ℕ in atTop,∀ (O : Set (Finset (Fin n))) (m : Finset (Fin n)→ℕ)
      (Z : Finset (Finset (Fin n))),Robust.Instance (ordinary n) {univ} q r lam n ζ O m Z →
      Robust.OrdinaryDivisible q r n m → ∃ D : OrdinarySources q r n b,
        installationFailure (q:=q) (r:=r) D.experiment D.roles M (listCount n)
          (C₀/(n:ℝ)^(q-r)) (((n:ℝ)^(q-r))⁻¹) ζ γ β O m Z ≤ ε*(n:ℝ)^(-a)

/-- CONDITIONAL robust ordinary step from precisely the physical installation
estimate at this rank and the strictly lower robust theorems. -/
theorem ordinary_step_of_installation {q r lam : ℕ} (hr : 1≤r) (rq : r<q) (hl : 1≤lam)
    (input : OrdinaryInstallationInput q r lam)
    (lower : ∀ j,1≤j → j<r → Robust.OrdinaryInput (q-j) (r-j) lam) :
    Robust.OrdinaryInput q r lam := by
  intro a ψ ap ψp
  let s := q-r
  have sp : 0<s := Nat.sub_pos_of_lt rq
  obtain ⟨g,C,gp,cp,finish⟩ := installed_ordinary_finish hr rq hl lower ap (half_pos ψp)
  obtain ⟨γ,β,ζ,C₀,b,M,hγ,small,hβ,hζ,ζγ,c₀,construct⟩ := input a ap g gp
  have four := ArmLists.total_rate s b (q.choose r) M (c:=(s.factorial:ℝ)) (slack:=ψ/2)
    (by positivity) (half_pos ψp) c₀ cp.le ((r:ℝ)+a+ψ/2)
  obtain ⟨N,hN⟩ := exists_nat_ge C₀
  let F := (s.factorial:ℝ)*(r+a+ψ)
  refine ⟨ζ,hζ,?_⟩
  apply eventually_atTop.mp
  filter_upwards [finish β hβ γ hγ small (1/2) (by norm_num), construct (1/2) (by norm_num),four,
    Bulk.log_rate_small F (ε:=1) (by norm_num),eventually_ge_atTop (max 1 N)] with n complete installed budget rateSmall hn
  intro O m Z data div
  obtain ⟨J,prep⟩ := installed O m Z data div
  let p := rate s n s.factorial (r+a+ψ)
  let pm := rate s n s.factorial (r+a+ψ/2)
  let pa := Bulk.Ordinary.auxiliaryRate s n C
  let role := C₀/(n:ℝ)^s
  let arm := ((n:ℝ)^s)⁻¹
  have one : 1≤n := by omega
  have nr : (1:ℝ)≤n := by exact_mod_cast one
  have np : 0<(n:ℝ) := zero_lt_one.trans_le nr
  have den : 0<(n:ℝ)^s := pow_pos np _
  have onePower := one_le_pow₀ (n:=s) nr
  have T : 0≤pm := by dsimp [pm,rate]; have := Real.log_nonneg nr; positivity
  have A : 0≤pa := by dsimp [pa,Bulk.Ordinary.auxiliaryRate];positivity
  have rp : 0≤role := div_nonneg c₀ den.le
  have rp' : role≤1 := (div_le_one den).mpr (hN.trans ((by exact_mod_cast (by omega : N≤n) : (N:ℝ)≤n).trans (le_self_pow₀ nr sp.ne')))
  have ar : 0≤arm := inv_nonneg.mpr den.le
  have ar' : arm≤1 := inv_le_one_of_one_le₀ onePower
  have top : p≤1 := rateSmall s sp
  have lim : pm+b*role+(q.choose r:ℕ)*M*listCount n*arm+pa≤p := by
    simpa only [pm,p,pa,role,arm,show (r:ℝ)+a+ψ/2+ψ/2=r+a+ψ by ring] using budget
  have costs : 0≤(b:ℝ)*role := by positivity
  have arms : 0≤(q.choose r:ℕ)*(M:ℝ)*listCount n*arm := by positivity
  have cmp := installed_comparison J.experiment J.roles (univ : Finset (Fin b)) (fun Q => Q.powersetCard r)
    M (listCount n) (q.choose r) ⟨rp,rp'⟩ ⟨ar,ar'⟩ ⟨T,by linarith only [top,lim,costs,arms,A]⟩
    ⟨A,by linarith only [top,lim,costs,arms,T]⟩ top (fun i hi => ⟨mem_univ _,J.legalRoles i hi⟩)
    J.legalArms (fun Q hQ => by rw [card_powersetCard,mem_ordinary.mp hQ])
    (by simpa only [card_univ,Fintype.card_fin] using lim) O m Z prep (by positivity : 0≤1/2*(n:ℝ)^(-a))
    (fun layers ready => complete ζ ζγ O m Z layers data div ready)
  apply le_trans _ cmp
  rw [show -a*Real.log n=Real.log n*(-a) by ring,←Real.rpow_def_of_pos np]
  linarith

/-- Strong rank induction removes the lower-rank robust hypotheses. The
installation estimates on the same diagonal q-r are the only open inputs. -/
theorem ordinary_robust_of_installations (s lam : ℕ) (sp : 0<s) (hl : 1≤lam) (r : ℕ) (hr : 1≤r)
    (input : ∀ k,1≤k → k≤r → OrdinaryInstallationInput (s+k) k lam) :
    Robust.OrdinaryInput (s+r) r lam := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    apply ordinary_step_of_installation hr (by omega) hl (input r hr le_rfl)
    intro j pos less
    rw [show s+r-j=s+(r-j) by omega]
    exact ih (r-j) (by omega) (by omega) (fun k hk cap => input k hk (by omega))

/-- CONDITIONAL sharp threshold on the original OrdinarySharp specification,
with its already verified subcritical conclusion and arbitrary λ≥1. -/
theorem ordinarySharp_of_installations {q r lam : ℕ} (hr : 1≤r) (rq : r<q) (hl : 1≤lam)
    (input : ∀ k,1≤k → k≤r → OrdinaryInstallationInput (q-r+k) k lam) : OrdinarySharp q r lam := by
  apply ordinarySharp_of_robust hr rq hl
  have h := ordinary_robust_of_installations (q-r) lam (by omega) hl r hr input
  rwa [show q-r+r=q by omega] at h

end DesignThresholds.Precover
