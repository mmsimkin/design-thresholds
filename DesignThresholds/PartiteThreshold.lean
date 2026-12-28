module

public import DesignThresholds.PartiteTemplateStart
public import DesignThresholds.PartiteInstallationConstants
public import DesignThresholds.PartiteInstallationRate
public import DesignThresholds.PartiteCommonMask
public import DesignThresholds.PartiteRunLaw
public import DesignThresholds.PartiteCompleteInstalled
public import DesignThresholds.Switch

@[expose] public section

/-! Physical installation on the common partite draw, conditional on the
bounded-multiplicity static transversal template. -/
noncomputable section
namespace DesignThresholds.Precover.Partite
open Finset Filter Switch Shared Cascade ReservePattern Bulk.Partite ArmLists PartiteLift
open OrdinaryDamage (terminalBeta terminalBeta_pos)
open scoped Classical
set_option synthInstance.maxSize 512
namespace Higher
open Switch.Partite.Run

theorem installation_of_template (h s lam : ℕ) (hs : 0<s) (hl : 0<lam)
    (static : ∃ mult, StaticInput (h+1+s) h mult) : InstallationInput (h+1+s) (h+1) lam := by
  intro a ap γ gp
  let q := h+1+s
  let r := h+1
  have rq : h+1<q := by dsimp [q];omega
  have hr := Nat.succ_pos h
  have gap : q-r=s := by dsimp [q,r];omega
  let η := γ^(h+1+1)
  have hp : 0<η := pow_pos gp _
  obtain ⟨mult,geometry⟩ := static
  obtain ⟨plan⟩ := placement_plan q h mult rq
  obtain ⟨κ₀,k₀,damageAt⟩ := partite_damage_of_counts rq hp
  obtain ⟨κ,kp,ks,kδ,kγ,μ,mp,muSmall,calibrate⟩ := installation_calibration plan gp k₀
  obtain ⟨v,prime,pattern⟩ := Switch.exists_pattern q r hr rq
  let A := ZMod (v+1)
  letI : Fact (v+1).Prime := ⟨prime⟩
  let sw : Switch.Pattern q r A := pattern.some
  have fresh : 0<Fintype.card (Fresh q A) := Fintype.card_pos_iff.mpr
    ⟨⟨(⟨0,by omega⟩,(1 : ZMod (v+1))),one_ne_zero⟩⟩
  obtain ⟨α,alp,slotDensity,sp,maskAt⟩ := Mask.Partite.common_realization sw hr rq fresh mp muSmall
  let σ := tolerance sw hr alp
  have σp := tolerance_pos sw hr alp
  let C := Pruning.serviceConstant (q.choose r)
  have cp := Pruning.serviceConstant_pos (q.choose r)
  let B := 2*Mask.Partite.degreeConstant q r μ
  have bp : 0≤B := mul_nonneg (by norm_num) (Mask.Partite.degreeConstant_pos rq.le mp).le
  let G := RoleHistory.price sw C B σ
  obtain ⟨ε,ep,es,ν,vp,chooseReserve⟩ := calibrate G (RoleHistory.price_nonneg sw cp.le bp σp)
  obtain ⟨θ,θp,_,init⟩ := template_start plan geometry rq ep es
  obtain ⟨ρ,rp,muRho,re,rγ,chooseSmall⟩ := chooseReserve θ θp
  obtain ⟨ω,wp,rolesAt⟩ := Sources.physical_installation_rate sw hr rq vp
  obtain ⟨D₀,d₀,degreeBound,maskTol,mt,common⟩ := maskAt ω wp
  obtain ⟨rate,rpos,roleLaw⟩ := rolesAt slotDensity D₀ sp d₀
  obtain ⟨τ,tp,damage⟩ := damageAt rp
  obtain ⟨χ,χp,ζ,zp,ξ,xp,low,top,zk,zt,zγ,zβ,droom,troom,aroom,cost,⟨bill⟩⟩ :=
    chooseSmall τ maskTol tp mt
  let β := terminalBeta r s ρ
  refine ⟨γ,β,ζ,rate,2*(r+2:ℝ),Fintype.card (Role sw),bill.M,gp,le_rfl,
    terminalBeta_pos rp,zp,zγ.le,rpos.le,by positivity,?_⟩
  intro err errp
  let countTol := ρ^(q.choose r*(q.choose r-1))/6
  have cpos : 0<countTol := div_pos (pow_pos rp _) (by norm_num)
  obtain ⟨N,enough⟩ := exists_nat_ge (1/κ)
  filter_upwards [common ρ rp muRho countTol cpos,damage xp,init,
    roleLaw a err ap errp bill.M,Setup.run_complete_rate (A:=A) q h bill.M rq.le bill.positive alp bill.fp (a+1),
    Setup.complete_installed (A:=A) h s hs rp gp.le zγ (by simpa only [q,Nat.add_sub_cancel_left] using zβ),
    eventually_ge_atTop (max N 2)] with n maskOK damageOK initOK finish run terminal size
  intro O m Z host _
  have nr : 2≤n := (le_max_right ..).trans size
  have np : 0<n := by omega
  have kn : 1≤κ*n := by
    rw [mul_comm]
    exact (div_le_iff₀ kp).mp (enough.trans (Nat.cast_le.mpr ((le_max_left ..).trans size)))
  let f := full r O m lam
  obtain ⟨x,col,apart,_,_,slotsMask,capacity,_,lo,hi,regular,ridges,supply,counts⟩ := maskOK ζ zp.le zt lam O m Z host
  let mask := Mask.Partite.vertices f x
  let raw := Mask.reserve x∩partite q n r
  let defects := Robust.defects O (partite q n r) m lam
  let D : PartiteDamage q h n := ⟨np,raw,defects,ρ⟩
  let R := initialHoles (partite q n) O r
  let orig := D.remaining R ∅
  have rank : D.H⊆partite q n r := inter_subset_right
  have origFull : orig=D.H∩f := PartiteDamage.initial_remaining host rank rfl
  have same : D.H∩f=Mask.Partite.fullReserve f x := by
    change (Mask.reserve x∩partite q n r)∩f=f∩Mask.reserve x
    ext S
    simp only [mem_inter]
    exact ⟨fun v=>⟨v.2,v.1.1⟩,fun v=>⟨⟨v.2,(mem_filter.mp v.1).1⟩,v.1⟩⟩
  have separated : Disjoint mask (D.H∩f) := same ▸ apart
  have sparse (I) (mem : I∈partite q n h) :
      (degree mask I:ℝ)≤2*q*μ*n ∧ (degree (D.H∩f) I:ℝ)≤2*q*ρ*n := by
    rw [same]
    exact ridges I mem
  obtain ⟨large,scale,start⟩ := initOK
  obtain ⟨Y,blocks,⟨st⟩,serve⟩ := start D host rank rfl mp.le (by linarith only [troom,χp])
    (fun I mem=>⟨(sparse I mem).1, (sparse I mem).2.trans (mul_le_mul_of_nonneg_right re (Nat.cast_nonneg n))⟩)
  have good : ¬partiteDamageFailure q h n κ η χ ζ ξ D.ρ D.H :=
    damageOK κ χ ζ ks χp.le zp.le droom raw counts
  let J := Sources.physical sw (Mask.Partite.host q r f Z x) (filter_subset ..)
  let slots := Mask.Partite.slots f x col
  have upper : (slots.card:ℝ)≤(n:ℝ)^r := by exact_mod_cast hi
  refine ⟨J,finish f Z x col O m ζ γ β _ lo upper capacity slotsMask regular ?_⟩
  intro H sampled draw
  let e : Switch.Partite.Run.Data q r n A := ⟨sw,f,Z,x,Sources.decoded sw H,slots.card,D₀*(n:ℝ)^(q-r),ν,C,draw⟩
  have fixedCap (I) (legal : I∈partite q n h) : (degree (mask∪D.defects) I:ℝ)≤(2*q*μ+ζ)*n := by
    have add : (degree (mask∪D.defects) I:ℝ)≤degree mask I+degree D.defects I := by
      unfold degree;rw [filter_union];exact_mod_cast card_union_le ..
    rw [add_mul]
    exact add.trans (add_le_add (sparse I legal).1 (host.sparse I legal))
  let z : Setup plan e bill.M := {
    D := D, O := O, m := m, lam := lam, ζ := ζ, κ := κ, χ := χ, η := η, ε := ε, δ := plan.δ
    base := 2*q*μ+ζ, σ := σ, φ := bill.failure, original := orig, Y := Y, blocks := blocks, fixed := mask∪D.defects
    host := host, forbidden := subset_union_right, full := rfl, regular := origFull ▸ inter_subset_right
    rq := rq, large := large, ep := ep, scale := scale, ds := le_rfl, es := es
    kn := kp.le, lowRoom := kδ, topRoom := troom, fixedCap := fixedCap
    mp := bill.positive, limit := bill.limit, serve := serve }
  have closedBudget := z.protected_of_prices (B:=B) kp χp xp.le zp.le zk kn σp bp (mul_nonneg d₀.le (by positivity))
    vp.le cp.le upper (mul_le_mul_of_nonneg_right degreeBound (by positivity)) rfl good cost bill.bounds
  have startState : z.Local z.initial ∅ := by
    change LocalState plan orig Y blocks orig ((mask∪D.defects)∪∅) _ ε
    simpa only [union_empty] using! st
  have sized : (2:ℝ)≤(n:ℝ)^(q-r) := (Nat.cast_le.mpr nr).trans (le_self_pow₀ (by exact_mod_cast np) (Nat.sub_pos_of_lt rq).ne')
  have result := run e z rfl rfl closedBudget startState sized supply J.experiment rfl
  apply le_trans _ result
  apply Bernoulli.prob_mono_event (by positivity) (inv_le_one_of_one_le₀ (by linarith only [sized]))
  intro F sub bad done
  exact bad.2 (terminal z rfl rfl hl rank rfl kγ hp.le le_rfl rγ aroom subset_union_left separated sparse H F rfl
    (Sources.allInstalled_rank J bill.M (listCount n) sampled sub) bad.1 done)

end Higher
end DesignThresholds.Precover.Partite
