module

public import DesignThresholds.CalibratedCopies
public import DesignThresholds.ListNetwork
public import DesignThresholds.CalibratedAbsorbers
public import DesignThresholds.PhysicalTemplateAssembly
public import DesignThresholds.PartiteTemplateStart
public import DesignThresholds.PartiteRootedAbsorber
public import DesignThresholds.PhysicalFillingSource

@[expose] public section

/-! The physical partite template in Proposition 11. The bound on sharing
is absolute. Both placement calibrations precede the input reserve density. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset Filter Replacement PartiteLift PartiteAbsorber Choices
open scoped Classical

theorem partite_template (q h : ℕ) (rq : h+1<q) : StaticInput q h 240 := by
  let r := h+1
  let d := max (q.choose r) 2
  let w := d*max 1 (copyWidth q r)*r
  obtain ⟨vars,b,pattern⟩ := bounded_pattern q r w (by omega) rq
  obtain ⟨B,δ₁,_,ε₁,ep₁,n₁,cal₁⟩ := choose_placement_constants r (copyWidth q r*2^r) (2*r+q*(2^q+1))
    (copyWidth q r) (copySource q r) 1 (Nat.cast_nonneg _) zero_le_one
  let K := poolBudget h B
  have kp : 0<K := poolBudget_pos h B cal₁.positive
  obtain ⟨D,δ₂,_,ε₂,ep₂,n₂,cal₂⟩ := choose_placement_constants r (b*2^r) (w+vars) b (120*K*b) K (by positivity) kp.le
  intro η positive
  let k := 240*(D h+K)
  have hp : 0<k := mul_pos (by norm_num) (add_pos (cal₂.positive h) kp)
  let ξ := min (min ε₁ ε₂) (η/k)
  have xp : 0<ξ := lt_min (lt_min ep₁ ep₂) (div_pos positive hp)
  have cost : 240*((D h+K)*ξ)≤η := by
    rw [←mul_assoc,mul_comm]
    exact (le_div_iff₀ hp).mp (min_le_right ..)
  obtain ⟨ε,ep,_,N,source⟩ := physical_source_list q h (by omega) ξ xp
  refine ⟨ε,ep,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop n₁,eventually_ge_atTop n₂,eventually_ge_atTop (w+1),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (1/ξ)] with n large hn₁ hn₂ room scale
  haveI : NeZero n := ⟨by omega⟩
  have unit : 1≤ξ*n := ((div_le_iff₀ xp).mp scale).trans_eq (mul_comm ..)
  intro X xr ridges
  obtain ⟨L,fills,ticks,guests,_⟩ := source n large X xr ridges
  obtain ⟨G,legal,width,near,charge,play⟩ := list_network X xr L fills ξ ticks guests
  obtain ⟨z,base⟩ := prepare_copies G legal cal₁ rq hn₁ xp ((min_le_left ..).trans (min_le_left ..)) unit charge guests
  have pool := copy_pool_bound z B cal₁.positive ξ xp.le base guests
  obtain ⟨data,valid,sep,loads⟩ := prepare_absorbers z (listRows_balanced L) d vars b width
    (fun a=>by
      apply le_trans _ (near a);apply le_of_eq
      with_reducible exact PredicateTransport.univ_filter_card (fun _=>Iff.rfl))
    (show w<n by omega) (pattern n) cal₂ rq hn₂ xp ((min_le_left ..).trans (min_le_right ..)) kp.le unit pool
  exact assembled_template z rq.le xr (fun a=>by
      apply le_trans _ (near a);apply le_of_eq
      with_reducible exact PredicateTransport.univ_filter_card (fun _=>Iff.rfl))
    (fun Y sub bal=>by
      obtain ⟨U,uu⟩ := play Y sub bal
      refine ⟨U,fun a=>?_⟩
      refine Eq.trans ?_ ((uu a).trans ?_)
      · with_reducible exact PredicateTransport.filter_card (fun _=>Iff.rfl)
      · exact PredicateTransport.ite_nat 0 1)
    data valid sep cost
    (fun S hs => by have sz := (mem_partite.mp hs).1;simpa [sz] using pool S sz.le)
    (fun S hs => by have sz := (mem_partite.mp hs).1;simpa [sz] using loads S sz.le)

end DesignThresholds.PartiteList
