module

public import DesignThresholds.DependentWindow
public import DesignThresholds.DependentBulkGeometry
public import DesignThresholds.DependentBulkTransfer

@[expose] public section

/-! A packing on genuine physical rows from a dependent untouched main
domain and one independent Bernoulli auxiliary sample. -/
noncomputable section
namespace DesignThresholds.Dependent
open Finset Bulk Bulk.Draw Bulk.Product Filter
open scoped Classical

theorem host_window (d lam r b K s : ℕ) (hd : 0<d) (hl : 0<lam) (sp : 0<s)
    {a ξ β A θ Cmain : ℝ} (ap : 0≤a) (xp : 0<ξ) (xs : ξ≤1/4) (bp : 0<β) (An : 0≤A) (tp : 0<θ) (cp : 0<Cmain)
    (size : 2*(r:ℝ)+a<b) :
    ∀ᶠ n : ℕ in atTop,∀ {V C X : Type} [DecidableEq V] [DecidableEq C]
    (Q Z ground : Finset (Finset V)) (_insideD : ground⊆Q) (U : Finset C) (face : C→Finset V) (Y roots : Finset (Finset V)),
    let row := physicalRow Q Z
    let bd (i : ↥(Q\Z)) := i.val.powersetCard r
    let p := Cmain*Real.log n/(n:ℝ)^s
    (∀i,bd i⊆roots) → U.image face⊆roots → Y⊆roots → roots.card≤K*n^r →
    ∀(W : ActionWeights (fun i=>Action (bd i) (Draw.fiber U face) face Y)) (v pick : Finset V→C),
    (∀f,face (v f)=f) → (∀f,face (pick f)=f) → Disjoint U (Y.image v) →
    ∀ eligible : ↥(Q\Z)→Prop,(∀i,eligible i → ∀f∈bd i,pick f∈U) →
    (∀i,(bd i).card=d) → (∀f,(Draw.fiber U face f).card≤lam) →
    ∀{w : X→ℝ} {T : Finset X},(∀x∈T,0≤w x) → ∀(P : X→Finset (Finset V)), Upper w T P ground p →
    (∀f∈U.image face,f.card=r) →
    (∀x∈T,0<w x → ∀f∈U.image face,2*θ*Real.log n≤DesignThresholds.degree (P x∩ground) f) →
    (∀f∈U.image face,((slots Q ground f\usable row bd eligible f).card:ℝ)≤lossListCutoff θ ((r:ℝ)+a) Cmain/2*(n:ℝ)^s) →
    (∀f∈roots,p*(Product.star bd f).card≤A*Real.log n) → (∀f,∑i∈Product.star bd f,W.aux i≤A*Real.log n) →
    ∀{t : ℝ},0≤t → t≤1 → (∀i,W.aux i=t) →
    (∀z∈Draw.pairs roots,(p+t)*((univ.filter (fun i=>z.1∈bd i ∧ z.2∈bd i)).card:ℝ)≤A*Real.log n/n) →
    (∀c∈Y.image v,countMean W.law (test (fun i=>resSides (bd i) (Draw.fiber U face) face Y v c))≤(bulkScale n:ℝ)^(1-ξ/2)/2) →
    (∀c∈U,|degreeMean W.law (fun _ o=>ordLabels v o) c-((bulkScale n:ℝ)-(bulkScale n:ℝ)^(3/4:ℝ)/2)|≤(bulkScale n:ℝ)^(3/4:ℝ)/8) →
    (∀c∈U,β*(bulkScale n:ℝ)^(1-ξ/2)≤degreeMean W.law (fun _ o=>resLabels v o) c ∧ degreeMean W.law (fun _ o=>resLabels v o) c≤2*bulkScale n) →
    ∀ success : X→Finset (Finset V)→Prop,(∀x∈T,∀H H',H⊆H' → success x H → success x H') →
    (∀x∈T,∀y : ∀i,Flag bd U face Y i,RealizedReady bd U face Y W v pick eligible ((bulkScale n:ℝ)^(1/4:ℝ))
      d b (ballSize n) lam (bulkScale n) ξ (mark (restrictMain row ground (P x)) y) → success x ((ActionWeights.auxSample y).map row)) →
    (∑x∈T,w x*Bernoulli.prob Q t (fun H=>¬success x H))≤ Dependent.mass w T*((5*K+K^2:ℕ):ℝ)*(n:ℝ)^(-a) := by
  let R := (r:ℝ)+a
  have rp : 0≤R := add_nonneg (Nat.cast_nonneg _) ap
  have cut := cutoff_pos tp rp cp
  filter_upwards [uniform_window d lam r b K hd hl ap xp xs bp An tp size,
    log_rate_small (mainCap A R) (half_pos cut),eventually_ge_atTop (1:ℕ)] with n ready tiny np
  intro V C X _ _ Q Z ground inQ U face Y roots row bd p inside ulive ylive nr W v pick vbase pbase disj
    eligible pos width mult w T nn P upper ranks minDeg miss main aux t t0 t1 tRate pair reserve ord central success up pack
  let M := fun x=>restrictMain row ground (P x)
  have np' : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have lp : 0≤Real.log n := Real.log_nonneg (by exact_mod_cast np)
  have pp : 0≤p := div_nonneg (mul_nonneg cp.le lp) (pow_nonneg np'.le _)
  have localUpper := restricted_upper nn row pp upper
  have rr := ready bd U face Y roots inside ulive ylive nr W v pick vbase pbase disj eligible pos width mult
    nn M pp t0 localUpper main aux (fun i=>(tRate i).le) pair reserve ord central
  have room := (div_le_iff₀ (pow_pos np' s)).mp (tiny s sp)
  have avail := physical_scarcity W nn P ground row bd eligible (U.image face) (slots Q ground)
    (fun _ _=>inter_subset_left) (fun f hf=>slot_correct Q Z ground f (ranks f hf)) np tp rp cp upper
    (fun x hx pos f hf=>by rw [slot_degree Q ground (P x) inQ];exact minDeg x hx pos f hf)
    miss (fun f _=>aux f) room
  have embedded : univ.map row⊆Q := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_map.mp hy
    exact (mem_sdiff.mp i.prop).1
  apply (physical_bound nn W t0 t1 tRate row Q embedded success up _ pack).trans (rr.trans ?_)
  let N := mass w T
  have wn : 0≤N := mass_nonneg nn
  have count := (card_le_card ulive).trans nr
  have smaller : ((U.image face).card:ℝ)*(n:ℝ)^(-R)≤K*(n:ℝ)^(-a) := by
    calc _ ≤ ((K:ℝ)*(n:ℝ)^r)*(n:ℝ)^(-R) := mul_le_mul_of_nonneg_right (by exact_mod_cast count : ((U.image face).card:ℝ)≤(K:ℝ)*(n:ℝ)^r) (Real.rpow_nonneg np'.le _)
         _ = _ := by rw [mul_assoc,←Real.rpow_natCast (n:ℝ) r,←Real.rpow_add np'];dsimp [R];ring_nf
  apply (add_le_add le_rfl avail).trans
  change N*_*((n:ℝ)^(-a))+N*(2*(U.image face).card*(n:ℝ)^(-R))≤N*_*((n:ℝ)^(-a))
  push_cast
  linarith only [mul_le_mul_of_nonneg_left smaller wn]

end DesignThresholds.Dependent
