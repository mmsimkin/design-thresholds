module

public import DesignThresholds.RolePreparation
public import DesignThresholds.BulkScale

@[expose] public section

/-! Role preparation at the polynomial degree and codegree scales of the common mask. -/
noncomputable section
namespace DesignThresholds.Shared
open Filter Topology Finset
open scoped Classical
universe u v
variable {I : Type*} [DecidableEq I]

private theorem tail_scale (b : ℕ) (a : ℝ) {β : ℝ} (hp : 0<β) :
    ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, β*n≤N →
      (b:ℝ)*Real.exp (-((N:ℝ)^(1/3:ℝ))) ≤ (n:ℝ)^(-a) := by
  let t := (1/3:ℝ)
  have tp : 0<t := by norm_num [t]
  let c := β^t
  have cp : 0<c := Real.rpow_pos_of_pos hp _
  have grow := (tendsto_rpow_atTop tp).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have decay := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3*a) c cp).comp grow).const_mul (b:ℝ)
  have small : ∀ᶠ n : ℕ in atTop, (b:ℝ)*(((n:ℝ)^t)^(3*a)*Real.exp (-c*(n:ℝ)^t))≤1 := by
    simpa [Function.comp_def] using decay.eventually_le_const (by simp)
  filter_upwards [small,eventually_ge_atTop (1:ℕ)] with n hn one
  intro N cap
  have pos : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have bound := Real.rpow_le_rpow (mul_nonneg hp.le pos.le) cap tp.le
  rw [Real.mul_rpow hp.le pos.le] at bound
  have ex := Real.exp_le_exp.mpr (neg_le_neg bound)
  rw [← Real.rpow_mul pos.le,show t*(3*a)=a by dsimp [t]; ring] at hn
  rw [Real.rpow_neg pos.le,← one_div]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos pos _)).mpr
  calc
    _ ≤ (b:ℝ)*Real.exp (-(c*(n:ℝ)^t))*(n:ℝ)^a :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ex (Nat.cast_nonneg _)) (Real.rpow_nonneg pos.le _)
    _ ≤ _ := by simpa only [neg_mul,mul_assoc,mul_comm (Real.exp _) _] using hn

/-- The degree tolerance is chosen before the common mask density constants.
At rate C/n^s, every role has a simultaneous service except with probability
at most n^(-a) for each fixed a. The role coordinates are physical blocks. -/
theorem prepare_roles_power (roles : Finset I) (d r s : ℕ) (hd : 0<d) (hr : 0<r) (hs : 0<s)
    {ν : ℝ} (hν : 0<ν) : ∃ ω : ℝ, 0<ω ∧ ∀ β D₀ : ℝ,0<β → 0<D₀ → ∃ C : ℝ,0<C ∧
    ∀ a : ℝ, ∀ᶠ n : ℕ in atTop, ∀ {E : Type u} {V : Type v} [DecidableEq E] [DecidableEq V] [Fintype V]
      (bd : E→Finset V) (host : Finset E) (vertices U : Finset V),
      β*(n:ℝ)^r≤U.card → (U.card:ℝ)≤(n:ℝ)^r → Set.InjOn bd (host:Set E) →
      vertices.card≤d*U.card → U⊆vertices → (∀ e∈host,bd e⊆vertices) →
      (∀ e∈host,(bd e∩U).card=1) → (∀ e∈host,(bd e).card=d) →
      (∀ x y,x≠y → (Greedy.through bd host x∩Greedy.through bd host y).card≤n^(s-1)) →
      (∀ v∈vertices,(1-ω)*(D₀*(n:ℝ)^s)≤(Greedy.through bd host v).card ∧
        ((Greedy.through bd host v).card:ℝ)≤D₀*(n:ℝ)^s) →
      Bernoulli.prob (roles ×ˢ host) (C/(n:ℝ)^s) (fun H =>
        ¬Nonempty (Prepared roles bd host H U.card (D₀*(n:ℝ)^s) ν (Pruning.serviceConstant d)))≤(n:ℝ)^(-a) := by
  obtain ⟨ω,hω,P,hP,N₀,law⟩ := prepare_roles.{u,v,_} d hd roles hν
  refine ⟨ω,hω,?_⟩
  intro β D₀ hβ hD₀
  let C := P/D₀
  have cp : 0<C := div_pos hP hD₀
  refine ⟨C,cp,?_⟩
  intro a
  filter_upwards [eventually_ge_atTop (1:ℕ),tendsto_natCast_atTop_atTop.eventually_ge_atTop C,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((N₀:ℝ)/β),Bulk.log_rate_small (r:ℝ) (mul_pos hω hD₀),
    tail_scale roles.card a hβ] with n one enough large logBound tail
  intro E V _ _ _ bd host vertices U lo hi simple size slots inside alone uniform codeg degrees
  have n1 : 1≤(n:ℝ) := by exact_mod_cast one
  have np := zero_lt_one.trans_le n1
  have grows (k : ℕ) (hk : 0<k) : (n:ℝ)≤(n:ℝ)^k := by
    simpa only [pow_one] using pow_le_pow_right₀ n1 (show 1≤k by omega)
  have Nle : β*n≤U.card := (mul_le_mul_of_nonneg_left (grows r hr) hβ.le).trans lo
  have NN : N₀≤U.card := Nat.cast_le.mp (le_trans (by
    have z := (div_le_iff₀ hβ).mp large
    simpa only [mul_comm] using z : (N₀:ℝ)≤β*n) Nle)
  have Npos : 0<(U.card:ℝ) := (mul_pos hβ np).trans_le Nle
  have log := Real.log_le_log Npos hi
  rw [Real.log_pow] at log
  have logarithmic := logBound 1 (by decide)
  simp only [pow_one] at logarithmic
  have linear := (div_le_iff₀ np).mp logarithmic
  have small : ((n^(s-1):ℕ):ℝ)*Real.log U.card ≤ ω*(D₀*(n:ℝ)^s) := by
    rw [Nat.cast_pow,show s=(s-1)+1 from by omega] at ⊢
    simp only [Nat.add_sub_cancel,pow_succ]
    nlinarith only [mul_le_mul_of_nonneg_left (log.trans linear) (pow_nonneg np.le (s-1))]
  have rate : P≤(C/(n:ℝ)^s)*(D₀*(n:ℝ)^s) := le_of_eq (by dsimp [C]; field_simp)
  have ready := law bd host vertices U (n^(s-1)) (D₀*(n:ℝ)^s) (C/(n:ℝ)^s)
    ⟨NN,mul_pos hD₀ (pow_pos np _),(div_le_one (pow_pos np _)).mpr (enough.trans (grows s hs)),rate,
      simple,size,slots,inside,alone,uniform,codeg,small,degrees⟩
  exact ready.trans (tail U.card Nle)

end DesignThresholds.Shared
