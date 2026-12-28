module

public import DesignThresholds.RankOneBudget
public import DesignThresholds.RankOneTerminal
public import DesignThresholds.PartiteCommonMask
public import DesignThresholds.PartiteInstallationRate
public import DesignThresholds.Switch

@[expose] public section

/-! The rank-one partite installation on a common annotated draw.
All source pools, service constants and retirement budgets are chosen
before the host. The final event uses the original Bernoulli block sample. -/
noncomputable section
namespace DesignThresholds.Precover.Partite
open Finset Filter Switch Shared Bulk.Partite ReservePattern OrdinaryDamage ArmLists RankOne
open scoped Classical
set_option synthInstance.maxSize 512

set_option maxHeartbeats 1800000 in
theorem rank_one_installation (s lam : ℕ) (hs : 0<s) (hl : 0<lam) : InstallationInput (1+s) 1 lam := by
  intro a ap γ gp
  let q := 1+s
  have rq : 1<q := by dsimp [q];omega
  have hq : 0<q := by omega
  have qp : (0:ℝ)<q := Nat.cast_pos.mpr hq
  obtain ⟨B,initial⟩ := State.initial q hq
  obtain ⟨κ₀,kp,damageAt⟩ := partite_damage_of_counts (q:=q) (k:=0) rq (pow_pos gp 2)
  let κ := min κ₀ (γ^2)
  have kn : 0≤κ := (lt_min kp (pow_pos gp 2)).le
  let μ := min ((1:ℝ)/(32*q)) (γ/(16*q))
  have mp : 0<μ := lt_min (by positivity) (by positivity)
  have muA : μ*(32*q)≤1 := (le_div_iff₀ (by positivity)).mp (min_le_left ..)
  have muB : μ*(16*q)≤γ := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  have mq : 2*q*μ≤1/16 := by linarith only [muA]
  have mg : 2*q*μ≤γ/8 := by linarith only [muB]
  have oneQ : (1:ℝ)≤q := by exact_mod_cast hq
  have muTiny : μ≤1/16 := by nlinarith only [mq,mul_le_mul_of_nonneg_right oneQ mp.le,mp]
  obtain ⟨v,prime,pattern⟩ := Switch.exists_pattern q 1 one_pos rq
  let A := ZMod (v+1)
  letI : Fact (v+1).Prime := ⟨prime⟩
  let sw : Switch.Pattern q 1 A := pattern.some
  have fresh : 0<Fintype.card (Fresh q A) := Fintype.card_pos_iff.mpr
    ⟨⟨(⟨0,hq⟩,(1 : ZMod (v+1))),one_ne_zero⟩⟩
  obtain ⟨α,alp,σ,sp,maskAt⟩ := Mask.Partite.common_realization sw one_pos rq fresh mp (by linarith only [muTiny])
  let service := Pruning.serviceConstant (q.choose 1)
  let K := 2*Mask.Partite.degreeConstant q 1 μ
  have Cn := (Pruning.serviceConstant_pos (q.choose 1)).le
  have Kn : 0≤K := mul_nonneg (by norm_num) (Mask.Partite.degreeConstant_pos rq.le mp).le
  obtain ⟨ν,vp,θ,θp,τ,tp,θγ,θcap,used,lost,priceM⟩ := prices B q (ArmState.tolerance_pos sw alp) gp Cn Kn
    (Nat.cast_nonneg (freshFaces q 1 A).card) (Nat.cast_nonneg (Fintype.card (Role sw)))
  obtain ⟨ε₀,ep,templ⟩ := initial θ θp
  let ρ := min ε₀ (min γ (1/8))/(4*q)
  have rp : 0<ρ := div_pos (lt_min ep (lt_min gp (by norm_num))) (by positivity)
  have rcap : 2*q*ρ≤ min ε₀ (min γ (1/8)) := by
    have h : ρ*(4*q)= min ε₀ (min γ (1/8)) := div_mul_cancel₀ _ (by positivity)
    linarith only [h,mul_pos qp rp]
  have re := rcap.trans (min_le_left ..)
  have rγ := rcap.trans ((min_le_right ..).trans (min_le_left ..))
  have rt := rcap.trans ((min_le_right ..).trans (min_le_right ..))
  have maskRoom : μ+ρ≤1 := by nlinarith only [rt,muTiny,mul_le_mul_of_nonneg_right oneQ rp.le,rp]
  obtain ⟨ω,wp,rolesAt⟩ := Sources.physical_installation_rate sw one_pos rq vp
  obtain ⟨D₀,d₀,degreeBound,maskTol,mt,common⟩ := maskAt ω wp
  obtain ⟨rate,rpos,roleLaw⟩ := rolesAt σ D₀ sp d₀
  obtain ⟨δ,dp,damage⟩ := damageAt rp
  let β := ReservePattern.OrdinaryDamage.terminalBeta 1 s ρ
  have bp : 0<β := ReservePattern.OrdinaryDamage.terminalBeta_pos rp
  let χ := min (δ/4) (1/8)
  have xp : 0<χ := lt_min (by positivity) (by norm_num)
  let ζ := min maskTol (min (δ/4) (min (γ/4) (min β (1/8))))
  have zp : 0<ζ := lt_min mt (lt_min (by positivity) (lt_min (by positivity) (lt_min bp (by norm_num))))
  have zt : ζ≤ maskTol := min_le_left ..
  have zδ : ζ≤δ/4 := (min_le_right ..).trans (min_le_left ..)
  have zγ : ζ≤γ/4 := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have zβ : ζ≤β := (min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  have zc : ζ≤1/8 := (min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))
  have room : χ+ζ≤δ := by linarith only [zδ,show χ≤δ/4 from min_le_left ..,dp]
  have gap : ζ<γ := by linarith only [zγ,gp]
  have auxRoom : ζ+θ+2*q*μ≤γ := by linarith only [θγ,zγ,mg,gp]
  obtain ⟨M,mpo,budget,φ,fp,ratePaid,bill⟩ := priceM χ xp
  refine ⟨γ,β,ζ,rate,2*(1+2),Fintype.card (Role sw),M,gp,le_rfl,bp,zp,gap.le,rpos.le,by norm_num,?_⟩
  intro err errp
  let η := ρ^(q.choose 1*(q.choose 1-1))/6
  have ηp : 0<η := div_pos (pow_pos rp _) (by norm_num)
  filter_upwards [common ρ rp maskRoom η ηp,damage (ξ:=1) one_pos,templ,
    roleLaw a err ap errp M,run_budget sw alp tp fp hq mpo budget ratePaid bill (a+1),
    RankOne.terminal (A:=A) s hs rp gp.le gap zβ,eventually_ge_atTop (2:ℕ)] with n maskOK damageOK start finish run install hn
  intro O m Z input _
  let f := full 1 O m lam
  obtain ⟨x,col,apart,_,resFull,slotsMask,capacity,_,lo,hi,regular,ridges,supply,counts⟩ := maskOK ζ zp.le zt lam O m Z input
  let Y := Mask.Partite.fullReserve f x
  let mask := Mask.Partite.vertices f x
  let defects := Robust.defects O (partite q n 1) m lam
  let allowed := Mask.Partite.host q 1 f Z x
  let fixed := mask∪defects
  let U := Mask.Partite.slots f x col
  let J := Sources.physical sw allowed (filter_subset ..)
  have zero : (∅ : RankOne.Face q n)∈partite q n 0 := by simp [mem_partite]
  have caps := ridges ∅ zero
  change (degree mask ∅:ℝ)≤2*q*μ*n ∧ (degree Y ∅:ℝ)≤2*q*ρ*n at caps
  simp only [degree,empty_subset,filter_true] at caps
  have defectCap : (defects.card:ℝ)≤ζ*n := by simpa only [degree,empty_subset,filter_true] using input.sparse ∅ zero
  have fixCap := (Nat.cast_le (α:=ℝ).mpr (card_union_le mask defects))
  push_cast at fixCap
  have np : 0<n := by omega
  have nr : (0:ℝ)<n := Nat.cast_pos.mpr np
  have hroom : θ*n+Y.card+fixed.card+χ*n<n := by
    change θ*n+Y.card+(mask∪defects).card+χ*n<n
    linarith only [caps.1,caps.2,defectCap,fixCap,mul_le_mul_of_nonneg_right mq nr.le,
      mul_le_mul_of_nonneg_right rt nr.le,mul_le_mul_of_nonneg_right θcap nr.le,
      mul_le_mul_of_nonneg_right zc nr.le,mul_le_mul_of_nonneg_right (show χ≤1/8 from min_le_right ..) nr.le,nr]
  obtain ⟨z,aux,blocks⟩ := start Y fixed (resFull.trans (filter_subset ..)) (caps.2.trans (mul_le_mul_of_nonneg_right re nr.le))
    (by linarith only [hroom,mul_nonneg xp.le nr.le])
  have good := damageOK κ χ ζ (min_le_left ..) xp.le zp.le room _ counts
  have high : (U.card:ℝ)≤(n:ℝ)^1 := by exact_mod_cast hi
  have ncap : (U.card:ℝ)≤n := by simpa only [pow_one] using high
  have sized : (2:ℝ)≤(n:ℝ)^(q-1) := (Nat.cast_le.mpr hn).trans (le_self_pow₀ (by exact_mod_cast np) (by omega))
  refine ⟨J,finish f Z x col O m ζ γ β _ lo high capacity slotsMask regular ?_⟩
  intro H roleSub draw
  let e : ArmData q n A := ⟨sw,f,Z,x,Sources.decoded sw H,U.card,D₀*(n:ℝ)^(q-1),ν,service,draw⟩
  have result := run e rfl vp.le Cn (mul_nonneg d₀.le (by positivity)) ncap
    (mul_le_mul_of_nonneg_right degreeBound (by positivity)) used lost sized supply Y fixed resFull
    (fun t ht out=>RankOne.full_away input.empty_good t ht (fun bad=>out (mem_union_right _ bad))) hroom z aux blocks J.experiment rfl
  apply le_trans _ result
  apply Bernoulli.prob_mono_event (by positivity) (inv_le_one_of_one_le₀ (by linarith only [sized]))
  intro F sub bad done
  exact bad.2 (install hl kn (min_le_right ..) rγ auxRoom input sw x H F apart good ridges np
    (Sources.allInstalled_rank J M (listCount n) roleSub sub) bad.1 draw done)

/-- The sharp threshold in rank one, on the unchanged target and for every positive multiplicity. -/
theorem partite_rank_one_sharp {q lam : ℕ} (rq : 1<q) (hl : 0<lam) : PartiteSharp q 1 lam := by
  apply partiteSharp_of_robust le_rfl rq hl
  apply partite_step_of_installation le_rfl rq hl
  · simpa only [show 1+(q-1)=q by omega] using rank_one_installation (q-1) lam (by omega) hl
  · omega

end DesignThresholds.Precover.Partite
