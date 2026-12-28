module

public import DesignThresholds.DependentFinishFibers
public import DesignThresholds.DependentPrecoverRate
public import DesignThresholds.DependentPartiteBulk
public import DesignThresholds.PartiteInstalled

@[expose] public section

/-! Complete a partite preparation using the exact conditional law on the
untouched domain. Reserve faces of residual demand zero are excluded from
the minimum-degree test. -/
noncomputable section
namespace DesignThresholds.Dependent
open Finset Filter Bernoulli Precover.Partite
open scoped Classical Topology

private theorem surviving_face {q r n lam : ℕ} {γ : ℝ} (D : Data q r lam n γ) {Y f}
    (pack : D.Packing Y) (live : f∈Bulk.Partite.faces r (D.remainder Y) D.special) :
    Cascade.Survives D.candidates f := by
  obtain ⟨good,undamaged⟩ := D.positive_unmarked pack live
  have rank := (mem_partite.mp (mem_filter.mp live).1).1
  intro S member sf
  rcases mem_union.mp member with low|hit
  · have ss := (D.host.legal S (mem_filter.mp low).2.1).1
    exact (mem_filter.mp low).2.2.1 (good S (Finset.ssubset_iff_subset_ne.mpr ⟨sf,fun eq=>ss.ne (eq ▸ rank)⟩))
  · exact undamaged ((eq_of_subset_of_card_le sf (rank.trans (mem_partite.mp (D.damagedRank hit)).1.symm).le) ▸ hit)

private theorem partite_last_fiber {q r n lam : ℕ} {γ β b K p err : ℝ} {D : Data q r lam n γ} {m Z layers}
    (prep : Preparation D m Z layers β) {Ω : Type} (w : Ω→ℝ) (U : Finset Ω) (P : Ω→Finset (Row q n))
    (nn : ∀x∈U,0≤w x) (legal : ∀x∈U,P x⊆partite q n q)
    (minimum : ∀x∈U,0<w x → ∀e∈partite q n r,0<D.initial e → b*Real.log n≤degree (P x) e)
    (upper : ∀v⊆D.exposed,Upper w (fiber U P D.exposed v) P ((partite q n q)\D.exposed) (K*Real.log n/(n:ℝ)^(q-r)))
    (pn : 0≤p) (p1 : p≤1)
    (packLaw : ∀Y,D.Packing Y → ∀ {X : Type} (w' : X→ℝ) (T : Finset X) (P' : X→Finset (Row q n))
      (ground : Finset (Row q n)),ground⊆partite q n q → (∀x∈T,0≤w' x) →
      Upper w' T P' ground (K*Real.log n/(n:ℝ)^(q-r)) →
      (∀x∈T,0<w' x → ∀f∈Bulk.Partite.faces r (D.remainder Y) D.special,(b/2)*Real.log n≤degree (P' x∩ground) f) →
      (∑x∈T,w' x*prob (partite q n q) p (fun H=>¬Bulk.Partite.Leaves r (D.remainder Y) D.special (((P' x∩ground)∪H)\(D.forbidden∪Y)))) ≤ mass w' T*err)
    {v B : Finset (Row q n)} (sub : v⊆D.exposed) (found : D.Packs (v∪B))
    (clear : Clear (partite q n r) D.candidates v ((b/4)*Real.log n)) :
    (∑x∈fiber U P D.exposed v,w x*prob (partite q n q) p (fun H=>¬Robust.Decomposes (partite q n r) Z m (P x∪B∪H∪layers)))≤
      mass w (fiber U P D.exposed v)*err := by
  obtain ⟨Y,chosen,pack⟩ := found
  let ground := (partite q n q)\D.exposed
  let T := fiber U P D.exposed v
  have inside {x} (hx : x∈T) := (mem_filter.mp hx).1
  have fresh (x) (hx : x∈T) (xp : 0<w x) (f) (live : f∈Bulk.Partite.faces r (D.remainder Y) D.special) :
      (b/2)*Real.log n≤degree (P x∩ground) f := by
    obtain ⟨rank,need⟩ := mem_filter.mp live
    have positive : 0<D.initial f := (need.trans_le (Nat.sub_le ..)).trans_le (Nat.sub_le ..)
    have raw := minimum x (inside hx) xp f rank positive
    have spent := clear f rank (surviving_face D pack live)
    have id := degree_remaining f (legal x (inside hx)) (mem_filter.mp hx).2
    change (_:ℝ)≤degree (P x∩(partite q n q\D.exposed)) f
    nlinarith only [raw,spent,id,Nat.cast_nonneg (degree v f) (α:=ℝ)]
  apply le_trans _ (packLaw Y pack w T P ground sdiff_subset (fun x hx=>nn x (inside hx)) (upper v sub) fresh)
  apply sum_le_sum
  intro x hx
  apply mul_le_mul_of_nonneg_left _ (nn x (inside hx))
  apply prob_mono_event pn p1
  intro H inQ no leaves
  have target : ((P x∩ground)∪H)∩Bulk.Partite.host q (D.forbidden∪Y)=((P x∩ground)∪H)\(D.forbidden∪Y) := by
    ext t
    simp only [Bulk.Partite.host,mem_inter,mem_union,Finset.mem_sdiff]
    have on := @legal x (inside hx) t;have aux := @inQ t
    tauto
  have vMain : v⊆P x := (mem_filter.mp hx).2 ▸ inter_subset_left
  have takeY : Y⊆P x∪B := chosen.trans (union_subset_union vMain Subset.rfl)
  have h := prep.finish (early:=P x∪B) (main:=P x∩ground) (aux:=H) takeY pack (target.symm ▸ leaves)
  have absorb : (P x∪B)∪(P x∩ground)=P x∪B := union_eq_left.mpr (inter_subset_left.trans subset_union_left)
  exact no (absorb ▸ h)

private theorem aux_valid (s : ℕ) (sp : 0<s) {C : ℝ} (cp : 0≤C) : ∀ᶠ n : ℕ in atTop,0≤auxiliaryRate s n C ∧ auxiliaryRate s n C≤1 := by
  filter_upwards [Bulk.scale_bounds,Bulk.log_rate_small (2*C) zero_lt_one] with n scale price
  refine ⟨by unfold auxiliaryRate;positivity,le_trans ?_ (price s sp)⟩
  unfold auxiliaryRate
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (mul_le_mul_of_nonneg_left scale.2 cp).trans_eq (by ring)


theorem prepared_partite_finish {q r lam : ℕ} (hr : 1≤r) (rq : r<q) (lp : 1≤lam)
    (lower : ∀j,1≤j → j<r → PartiteInput (q-j) (r-j) lam)
    {a b K τ : ℝ} (ap : 0<a) (bp : 0<b) (kp : 0<K) (tp : 0<τ) :
    ∃ g pre bulk : ℝ,0<g ∧ 0<pre ∧ 0<bulk ∧ ∀ β Bstar : ℝ,0<β → 0≤Bstar → ∀ γ : ℝ,0<γ → γ≤g →
    ∀ᶠ n : ℕ in atTop,∀(D : Data q r lam n γ) (m : Row q n→ℕ) (Z layers : Finset (Row q n)),
      Preparation D m Z layers β →
      (∀e∈partite q n (r-1),∀ I∈ordinary q r,∀J∈ordinary q r,e.image Prod.fst⊆I → e.image Prod.fst⊆J →
        |ReserveThinning.faceProjection I e D.special-ReserveThinning.faceProjection J e D.special|≤Bstar*Real.sqrt (n*Real.log n)) →
      ∀{Ω : Type} (w : Ω→ℝ) (U : Finset Ω) (P : Ω→Finset (Row q n)),
      (∀x∈U,0≤w x) → (∀x∈U,P x⊆partite q n q) →
      Exposure w U P (partite q n q) (starFamily (partite q n q) (partite q n r)) (τ*(n:ℝ)^(q-r)) (K*Real.log n/(n:ℝ)^(q-r)) →
      (∀x∈U,0<w x → ∀e∈partite q n r,0<D.initial e → b*Real.log n≤degree (P x) e) →
      (∑x∈U,w x*expect (partite q n q) (auxiliaryRate (q-r) n pre) (fun B=>
        prob (partite q n q) (auxiliaryRate (q-r) n bulk) (fun H=>¬Robust.Decomposes (partite q n r) Z m (P x∪B∪H∪layers)))) ≤ mass w U*(n:ℝ)^(-a) := by
  have aa : 0<a+1 := by linarith
  obtain ⟨g,pre,gp,pp,run⟩ := Dependent.partite_precover hr rq lower bp kp tp aa
  obtain ⟨δ,bulk,dp,cp,finish⟩ := Bulk.Partite.dependent_bulk (lam:=lam) hr rq lp aa.le (half_pos bp) kp
  let F := 2+(q.choose r:ℝ)
  have fp : 0<F := by dsimp [F];positivity
  refine ⟨min g (min 1 (δ/F)),pre,bulk,lt_min gp (lt_min zero_lt_one (div_pos dp fp)),pp,cp,?_⟩
  intro β Bstar βp Bn γ γp small
  have unit := (small.trans (min_le_right ..)).trans (min_le_left ..)
  have tol : Data.postTolerance q r γ≤δ := by
    change F*γ≤δ
    rw [mul_comm,←le_div_iff₀ fp]
    exact (small.trans (min_le_right ..)).trans (min_le_right ..)
  let s := q-r
  have sp : 0<s := Nat.sub_pos_of_lt rq
  filter_upwards [run γ γp (small.trans (min_le_left ..)),finish (β/2) Bstar (half_pos βp) Bn 1 zero_lt_one,
    aux_valid s sp pp.le,aux_valid s sp cp.le,scalar_rate 2 0 a,eventually_ge_atTop (1:ℕ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((lam:ℝ)/γ),tendsto_natCast_atTop_atTop.eventually_ge_atTop (2*lam/β)]
    with n preRun post preRate auxRate scalar np room plenty
  intro D m Z layers prep discrep Ω w U P nn legal ex minimum
  obtain ⟨adm,trial⟩ := preRun D
  let Q := partite q n q
  let R := D.exposed
  let p := auxiliaryRate s n pre
  let h := auxiliaryRate s n bulk
  let err := (n:ℝ)^(-(a+1))
  let good (v B : Finset (Row q n)) := D.Packs (v∪B) ∧ Clear (partite q n r) D.candidates v ((b/4)*Real.log n)
  let after (x : Ω) (B : Finset (Row q n)) := prob Q h (fun H=>¬Robust.Decomposes (partite q n r) Z m (P x∪B∪H∪layers))
  have cut := trial w U P p preRate.1 preRate.2 le_rfl nn legal ex minimum
  have valid : R⊆Q := filter_subset ..
  have error_nonneg : 0≤err := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have large : (lam:ℝ)≤γ*n := ((div_le_iff₀ γp).mp room).trans_eq (mul_comm ..)
  have enough : (lam:ℝ)≤β*(n:ℝ)^s/2 := by
    have bigger := mul_le_mul_of_nonneg_left (le_self_pow₀ (by exact_mod_cast np : (1:ℝ)≤n) sp.ne') βp.le
    nlinarith only [bigger,(div_le_iff₀ βp).mp plenty]
  have pastUpper := ex R valid adm
  have fiberBound (v) (vsub : v⊆R) (B) (_sub : B⊆R) (useful : good v B) :
      (∑x∈fiber U P R v,w x*after x B) ≤ mass w (fiber U P R v)*err := by
    apply partite_last_fiber prep w U P nn legal minimum pastUpper auxRate.1 auxRate.2 ?_ vsub useful.1 useful.2
    intro Y pack X w' T P' ground inside nn' upper degreeMin
    have spare (I) (rk : I∈partite q n (r-1)) : (degree D.special I:ℝ)≤Data.postTolerance q r γ*n := by
      have ri := (mem_partite.mp rk).1
      have d : (2:ℝ)*γ≤F*γ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) γp.le
      exact (D.special_ridge γp.le unit I (by omega)).trans (mul_le_mul_of_nonneg_right d (Nat.cast_nonneg n))
    have cert := post _ (mul_nonneg fp.le γp.le) tol D.D (D.remainder Y) D.special (D.forbidden∪Y)
      (D.post_instance rq γp.le unit np large pack) (D.post_balanced pack) D.special_rank
      (fun f hf=>D.reserve_positive pack prep.available hf) spare discrep (fun f hf=>D.post_reserve enough prep.supply pack hf)
      w' T P' ground inside nn' upper degreeMin
    simpa only [mul_one] using! cert
  have completed := finish_fibers w U P R p err good after nn preRate.1 preRate.2 error_nonneg
      (fun x _ B _=>(prob_mono_event auxRate.1 auxRate.2 (host:=Q) (A:=fun H=>¬Robust.Decomposes (partite q n r) Z m (P x∪B∪H∪layers))
        (B:=fun _=>True) (fun _ _ _=>True.intro)).trans_eq (prob_true Q h)) fiberBound
  apply le_trans (mixed_restrict valid w U preRate.1 preRate.2 nn after ?_) (completed.trans ?_)
  · intro x _ B _
    apply prob_mono_event auxRate.1 auxRate.2
    intro H _ no yes
    obtain ⟨Y,sub,cover⟩ := yes
    exact no ⟨Y,sub.trans (sdiff_subset_sdiff (union_subset_union (union_subset_union (union_subset_union Subset.rfl inter_subset_left)
      Subset.rfl) Subset.rfl) Subset.rfl),cover⟩
  · have preCost : mixed w U R p (fun x H=>if good (P x∩R) H then 0 else 1) ≤ mass w U*err := by
      apply le_trans _ cut
      apply mixed_mono nn _ preRate.1 preRate.2
      intro x _ H _
      by_cases yes : good (P x∩R) H
      · rw [ite_eq_left yes];split <;>norm_num
      · have rule : ¬(D.Packs ((P x∩D.exposed)∪H) ∧ Clear (partite q n r) D.candidates (P x∩D.exposed) ((b/4)*Real.log n)) := yes
        rw [ite_eq_right yes,ite_eq_left rule]
    apply (add_le_add preCost le_rfl).trans
    have price := scalar 2 (by simp)
    simp only [Nat.cast_zero,add_zero,Nat.cast_ofNat] at price
    change mass w U*(n:ℝ)^(-(a+1))+mass w U*(n:ℝ)^(-(a+1))≤_
    nlinarith only [mul_le_mul_of_nonneg_left price (mass_nonneg nn)]

/-- The fully prepared fixed host at an arbitrary positive reserve density.
Both independent auxiliary prices precede that density and the partite
projection-discrepancy constant. -/
theorem installed_partite_finish {q r lam : ℕ} (hr : 1≤r) (rq : r<q) (lp : 1≤lam)
    (lower : ∀j,1≤j → j<r → PartiteInput (q-j) (r-j) lam)
    {a b K τ : ℝ} (ap : 0<a) (bp : 0<b) (kp : 0<K) (tp : 0<τ) :
    ∃ g pre bulk : ℝ,0<g ∧ 0<pre ∧ 0<bulk ∧ ∀ β Bstar : ℝ,0<β → 0≤Bstar → ∀ γ : ℝ,0<γ → γ≤g →
    ∀ᶠ n : ℕ in atTop,∀ζ : ℝ,ζ≤γ → ∀(O : Set (Row q n)) (m : Row q n→ℕ) (Z layers : Finset (Row q n)),
      Robust.Instance (partite q n) (Robust.partClasses q n) q r lam n ζ O m Z →
      Robust.Balanced q r n m → Nonempty (Installed q r n ζ γ β Bstar O m Z layers) →
      ∀{Ω : Type} (w : Ω→ℝ) (U : Finset Ω) (P : Ω→Finset (Row q n)), (∀x∈U,0≤w x) → (∀x∈U,P x⊆partite q n q) →
      Exposure w U P (partite q n q) (starFamily (partite q n q) (partite q n r)) (τ*(n:ℝ)^(q-r)) (K*Real.log n/(n:ℝ)^(q-r)) →
      (∀x∈U,0<w x → ∀e∈partite q n r,0 < m e → b*Real.log n≤degree (P x) e) →
      (∑x∈U,w x*expect (partite q n q) (auxiliaryRate (q-r) n pre) (fun B=>
        prob (partite q n q) (auxiliaryRate (q-r) n bulk) (fun H=>¬Robust.Decomposes (partite q n r) Z m (P x∪B∪H∪layers)))) ≤ mass w U*(n:ℝ)^(-a) := by
  obtain ⟨g,pre,bulk,gp,pp,cp,run⟩ := Dependent.prepared_partite_finish hr rq lp lower ap bp kp tp
  refine ⟨g,pre,bulk,gp,pp,cp,?_⟩
  intro β Bstar βp Bn γ γp small
  filter_upwards [run (β/2) Bstar (half_pos βp) Bn γ γp small] with n ready
  intro ζ tol O m Z layers inst balanced saved Ω w U P nn legal ex minimum
  obtain ⟨I⟩ := saved
  obtain ⟨prep⟩ := I.preparation inst balanced tol
  apply ready (I.data inst balanced tol) m Z layers prep ?_ w U P nn legal ex
  · intro x hx pos f hf live
    exact minimum x hx pos f hf (live.trans_le (Nat.sub_le ..))
  · rw [I.special_eq inst balanced tol]
    exact I.discrepancy

end DesignThresholds.Dependent
