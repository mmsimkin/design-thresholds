module

public import DesignThresholds.FinalConstants
public import DesignThresholds.InitialClosure
public import DesignThresholds.OrdinarySources
public import DesignThresholds.ServicedRun
public import DesignThresholds.MachineSafety
public import DesignThresholds.PreparedRunRate
public import DesignThresholds.PhysicalInstallationRate

@[expose] public section

/-! The ordinary installation on the common mask. All constants precede
the host and its physical role and arm arrays. -/
noncomputable section
namespace DesignThresholds.Precover
open Finset Filter Switch Shared Cascade ReservePattern ReservePattern.OrdinaryDamage Template.TopPlacement ArmLists
open scoped Classical
open Machine

theorem ordinary_installation (h s lam : ℕ) (hs : 0<s) (hl : 0<lam) :
    OrdinaryInstallationInput (h+1+s) (h+1) lam := by
  intro a ap γ gp
  let q := h+1+s
  let r := h+1
  have rq : h+1<q := by dsimp [q];omega
  have hr := Nat.succ_pos h
  have gap : q-r=s := by dsimp [q,r];omega
  let η := γ^(h+1+1)
  have hp : 0<η := pow_pos gp _
  obtain ⟨b,hb,p,δ,dp,pRoom,dyn⟩ := mask_template q h rq
  obtain ⟨κ₀,k₀,damageAt⟩ := ordinary_damage_of_counts rq hp
  obtain ⟨κ,kp,ks,kδ,kγ,μ,mp,calibrate⟩ := final_constants p gp dp k₀
  obtain ⟨v,prime,pattern⟩ := Switch.exists_pattern q r hr rq
  let A := ZMod (v+1)
  letI : Fact (v+1).Prime := ⟨prime⟩
  let sw : Switch.Pattern q r A := pattern.some
  have fresh : 0<Fintype.card (Fresh q A) := Fintype.card_pos_iff.mpr
    ⟨⟨(⟨0,by omega⟩,(1 : ZMod (v+1))),one_ne_zero⟩⟩
  obtain ⟨α,alp,slotDensity,sp,maskAt⟩ := Mask.ordinary_common_realization sw hr rq fresh mp
  let σ := Machine.overloadTolerance sw alp
  have σp := Machine.overloadTolerance_pos sw alp
  let C := Pruning.serviceConstant (q.choose r)
  have cp := Pruning.serviceConstant_pos (q.choose r)
  let B := 2*Mask.degreeConstant q r μ
  have bp : 0≤B := mul_nonneg (by norm_num) (Mask.degreeConstant_pos rq.le mp).le
  let G := RoleHistory.price sw C B σ
  obtain ⟨ε,ep,es,ν,vp,ρ,rp,muRho,re,rγ,chooseSmall⟩ :=
    calibrate G (RoleHistory.price_nonneg sw cp.le bp σp)
  obtain ⟨ω,wp,rolesAt⟩ := OrdinarySources.physical_installation_rate sw hr rq vp
  obtain ⟨D₀,d₀,degreeBound,maskTol,mt,common⟩ := maskAt ω wp
  obtain ⟨rate,rpos,roleLaw⟩ := rolesAt slotDensity D₀ sp d₀
  obtain ⟨τ,tp,damage⟩ := damageAt rp
  obtain ⟨χ,χp,ζ,zp,ξ,xp,low,top,zk,zt,zγ,zβ,droom,troom,aroom,cost,⟨bill⟩⟩ :=
    chooseSmall τ maskTol tp mt
  let β := terminalBeta r s ρ
  refine ⟨γ,β,ζ,rate,Fintype.card (Role sw),bill.M,gp,le_rfl,terminalBeta_pos rp,zp,zγ.le,rpos.le,?_⟩
  intro err errp
  let countTol := ρ^(q.choose r*(q.choose r-1))/6
  have cpos : 0<countTol := div_pos (pow_pos rp _) (by norm_num)
  obtain ⟨N,enough⟩ := exists_nat_ge (1/κ)
  filter_upwards [common ρ rp muRho countTol cpos,damage xp,dyn ε ep es,
    roleLaw a err ap errp bill.M,ClosingSetup.prepared_run_bound (A:=A) h s bill.M hs bill.positive rp zγ
      (by simpa only [q,r,Nat.add_sub_cancel_left] using zβ : ζ≤terminalBeta r s ρ) alp bill.fp (a+1),eventually_ge_atTop (max N (max (q*Fintype.card A) (max r 2)))]
    with n maskOK damageOK templ finish physical size
  intro O m Z host _
  have nr : 2≤n := (le_max_right r 2).trans ((le_max_right ..).trans ((le_max_right ..).trans size))
  have np : 0<n := by omega
  have space : q*Fintype.card A≤n := (le_max_left ..).trans ((le_max_right ..).trans size)
  have rn : r≤n := (le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans size))
  have kn : 1≤κ*n := by
    rw [mul_comm]
    exact (div_le_iff₀ kp).mp (enough.trans (Nat.cast_le.mpr ((le_max_left ..).trans size)))
  let full := plus r O m lam
  obtain ⟨x,col,apart,maskFull,resFull,slotsMask,capacity,_,lo,hi,regular,ridges,supply,counts⟩ :=
    maskOK ζ zp.le zt lam O m Z host
  let raw := Mask.reserve x∩ordinary n r
  let defects := Robust.defects O (ordinary n r) m lam
  obtain ⟨D,draw,df,dr⟩ := choose_damage rq.le rn raw defects ρ
  have rk : D.H⊆ordinary n r := draw ▸ inter_subset_right
  have good : ¬ordinaryDamageFailure q h n κ η χ ζ ξ D.ρ D.H := by
    rw [dr,draw]
    exact damageOK κ χ ζ ks χp.le zp.le droom raw counts
  let mask := Mask.vertices full x
  let X := D.H∩full
  have same : X=Mask.ordinaryReserve full x := by
    change D.H∩full=full∩Mask.reserve x
    rw [draw]
    ext S
    simp only [raw,mem_inter]
    exact ⟨fun a => ⟨a.2,a.1.1⟩,fun a => ⟨⟨a.2,(mem_filter.mp a.1).1⟩,a.1⟩⟩
  have separated : Disjoint mask X := same ▸ apart
  have sparse (S : Site n) (mem : S∈ordinary n h) :
      (degree mask S:ℝ)≤2*μ*n ∧ (degree X S:ℝ)≤2*ρ*n := by
    rw [same]
    exact ridges S mem
  obtain ⟨large,scale,init⟩ := templ
  have room : 2*μ+ζ≤δ := by linarith only [troom,χp]
  obtain ⟨Y,blocks,initial,well,res,ban⟩ := init D lam ζ μ ρ O m Z mask host rk df separated.symm sparse mp.le re room
  let z : ClosingSetup D p := {
    init := initialHoles (ordinary n) O r
    fixed := mask∪D.defects
    σ := σ
    κ := κ
    χ := χ
    η := η
    base := 2*μ+ζ
    cap := by intro S sz; rw [df]; exact fixed_bans host (fun S mem => (sparse S mem).1) S sz
    kn := kp.le
    scale := kn
    lower := fun S => by
      have bound := initial_hole_load host (fun v => ⟨univ,mem_singleton_self _,mem_univ v⟩) zp.le S
      simp only [card_singleton,Nat.cast_one,one_mul] at bound
      exact bound.trans (by linarith only [mul_le_mul_of_nonneg_right zk (Nat.cast_nonneg n (α:=ℝ))])
    lowRoom := kδ.trans pRoom
    topRoom := troom.trans pRoom }
  let roleHost := Mask.ordinaryHost q r full Z x
  let J := OrdinarySources.physical sw roleHost (filter_subset ..)
  let slots := Mask.slots full x col
  have upper : (slots.card:ℝ)≤(n:ℝ)^r := by exact_mod_cast hi
  refine ⟨J,finish full Z x col O m ζ γ β lo upper capacity slotsMask regular ?_⟩
  intro H sampled ready
  let e : Machine.Data q h n A := {
    sw := sw
    full := full
    forbidden := Z
    color := x
    sample := OrdinarySources.decoded sw H
    N := slots.card
    D := D₀*(n:ℝ)^(q-r)
    ν := ν
    C := C
    prepared := ready
    rq := rq.le
    space := space }
  have dpos : 0≤e.D := mul_nonneg d₀.le (pow_nonneg (Nat.cast_nonneg n) _)
  have cap : e.D≤B*(n:ℝ)^(q-r) := mul_le_mul_of_nonneg_right degreeBound (pow_nonneg (Nat.cast_nonneg n) _)
  have num : ClosingSetup.Prices p bill.M ε ζ ν ξ low top bill.failure G := bill.bounds
  have clean := z.protected_initial (e:=e) host rfl df good np ep.le kp χp σp bill.fp.le xp.le zp.le zk bp
    dpos vp.le cp.le upper cap cost num
  obtain ⟨snap,R,valid⟩ := z.first_state e initial large ep (es.trans pRoom) scale bill.positive (fun S hs =>
    Nat.le_of_lt_succ (mem_filter.mp hs).2.1) well res ban clean
  have joint := physical D z e dr hl host rfl rk df rfl Subset.rfl kγ hp.le le_rfl rγ aroom separated sparse
    supply good kp χp σp le_rfl xp.le zp.le zk bp dpos vp.le cp.le upper (by simpa only [gap] using cap)
    bill.limit cost num snap R large ep (es.trans pRoom) scale H sampled rfl valid
  simpa only [gap] using joint

/-- The robust ordinary threshold for each fixed design parameter triple. -/
theorem ordinary_robust {q r lam : ℕ} (hr : 1≤r) (rq : r<q) (hl : 1≤lam) :
    Robust.OrdinaryInput q r lam := by
  let s := q-r
  have sp : 0<s := Nat.sub_pos_of_lt rq
  have th := ordinary_robust_of_installations s lam sp hl r hr (fun k hk _ => by
    obtain ⟨h,eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    rw [eq,Nat.add_comm s h.succ]
    exact ordinary_installation h s lam sp hl)
  simpa only [s,Nat.sub_add_cancel rq.le] using th

/-- The original ordinary sharp threshold, including its distinct physical
blocks and arbitrary positive multiplicity. -/
theorem ordinary_sharp {q r lam : ℕ} (hr : 1≤r) (rq : r<q) (hl : 1≤lam) : OrdinarySharp q r lam :=
  ordinarySharp_of_robust hr rq hl (ordinary_robust hr rq hl)

end DesignThresholds.Precover
