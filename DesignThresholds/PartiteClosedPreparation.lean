module

public import DesignThresholds.PartiteClosingDamage
public import DesignThresholds.ClosedPreparation
public import DesignThresholds.PartiteInstalled

@[expose] public section

/-! Terminal deletion geometry and the subreserve in the partite installation. -/
noncomputable section
namespace DesignThresholds.ReservePattern.PartiteDamage
open Finset Cascade ReserveThinning
open scoped Classical

open OrdinaryDamage (terminalBeta)

variable {q h n s lam : ℕ} {ζ κ χ η γ : ℝ}

theorem closed_extension_loss (D : PartiteDamage q h n) {R T : Finset (Finset (Fin q × Fin n))}
    {overloaded : (Finset (Fin q × Fin n))→Prop} (closed : (D.rule T overloaded κ χ η).closed R)
    (hk : 0≤κ) (O : Set (Finset (Fin q × Fin n))) (legal : ∀ S∈O,S∈partite q n S.card) (C : (Finset (Fin q × Fin n))) (live : C∈terminalGood (h+1) R)
    (small : C.card+1<h+1) (i : Fin q) :
    (((Bulk.Partite.part n i).filter (fun v => v∉C ∧ insert v C∈O ∧ insert v C∉terminalGood (h+1) R)).card:ℝ)
      ≤ 2^h * κ * n := by
  have load (S : (Finset (Fin q × Fin n))) (sub : S⊆C) : extensionLoad R S≤κ*n := by
    have rk := card_le_card sub
    have hz : Survives R S := fun A ha atS => live.2.2 A ha (atS.trans sub)
    exact ((Closing.after_closure _ closed S (by omega) hz).1 (by omega)).le
  have inc : (Bulk.Partite.part n i).filter (fun v => v∉C ∧ insert v C∈O ∧ insert v C∉terminalGood (h+1) R) ⊆
      ((Bulk.Partite.part n i) \ C).filter (fun v => ∃ S∈R,S⊆insert v C) := by
    intro v hv
    obtain ⟨inPart,notin,was,dead⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨inPart,notin⟩,?_⟩
    by_contra! none
    exact dead ⟨by rwa [card_insert_of_notMem notin],legal _ was,none⟩
  have estimate := (Nat.cast_le.mpr (card_le_card inc)).trans (deleted_extension_bound R C (Bulk.Partite.part n i) live.2.2 load)
  rw [mul_assoc]
  exact estimate.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega : C.card≤h)) (by positivity))

theorem closed_damage_degree (D : PartiteDamage q h n) {R T : Finset (Finset (Fin q × Fin n))}
    {overloaded : (Finset (Fin q × Fin n))→Prop} (closed : (D.rule T overloaded κ χ η).closed R)
    (hη : 0≤η) (C : (Finset (Fin q × Fin n))) (rank : C.card=h) :
    (degree (D.damaged R T) C:ℝ)≤η*n := by
  by_cases live : Survives R C
  · exact ((Closing.after_closure _ closed C rank.le live).2.2 rank).2
  · have gone : star (D.damaged R T) C=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨bad,sub⟩ := mem_filter.mp he
      obtain ⟨face,good,_⟩ := mem_filter.mp bad
      have er := (mem_partite.mp face).1
      exact live (good C (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => by rw [eq,er] at rank; omega⟩)).2.2
    change ((star _ C).card:ℝ)≤_
    rw [gone,card_empty,Nat.cast_zero]; positivity

private theorem central_restriction {n q r : ℕ} (Z Y : Finset (Finset (Fin q × Fin n))) (e : (Finset (Fin q × Fin n))) :
    ((central (partite q n q) Y r e).card:ℝ)≤
      (central (Bulk.Partite.host q Z) Y r e).card+degree Z e := by
  have inc : central (partite q n q) Y r e ⊆ central (Bulk.Partite.host q Z) Y r e ∪ star Z e := by
    intro Q hQ
    obtain ⟨size,root,rest⟩ := mem_filter.mp hQ
    by_cases forbidden : Q∈Z
    · exact mem_union_right _ (mem_filter.mpr ⟨forbidden,(mem_powersetCard.mp root).1⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨size,forbidden⟩,root,rest⟩)
  exact_mod_cast (card_le_card inc).trans (card_union_le ..)

/-- Named thinning is uniform in the terminal record list and the retirement
set. Its supply is counted among physical q-blocks outside Z. -/
theorem terminal_reserve (h s : ℕ) (hs : 0<s) {ρ : ℝ} (hp : 0<ρ) :
    ∃ N : ℕ,∀ n≥N,∀ (D : PartiteDamage (h+1+s) h n), D.ρ=ρ →
    ∀ (R T Z : Finset (Finset (Fin (h+1+s) × Fin n))) (ζ : ℝ), ζ≤terminalBeta (h+1) s ρ →
    D.H⊆partite (h+1+s) n (h+1) →
    (∀ e∈partite (h+1+s) n (h+1),(degree Z e:ℝ)≤ζ*(n:ℝ)^s) →
    ∃ Y⊆D.remaining R T,(∀ e∈partite (h+1+s) n (h+1),
      Robust.GoodFace (terminalGood (h+1) R) e → e∉D.damaged R T →
      terminalBeta (h+1) s ρ*(n:ℝ)^s≤(central (Bulk.Partite.host (h+1+s) Z) Y (h+1) e).card) ∧
      ∀e∈partite (h+1+s) n h,∀I∈ordinary (h+1+s) (h+1),∀J∈ordinary (h+1+s) (h+1),
        e.image Prod.fst⊆I → e.image Prod.fst⊆J →
        |faceProjection I e Y-faceProjection J e Y|≤(2*((h+1:ℕ)+2:ℝ))*Real.sqrt (n*Real.log n) := by
  let d := (h+1+s).choose (h+1)
  let pStar := ρ^(d*(d-1))
  obtain ⟨N,thin⟩ := partite_named_reserve (h+1) s (by omega) hs (show 0<pStar by dsimp [pStar]; positivity)
  refine ⟨N,?_⟩
  intro n hn D density R T Z ζ tol rank sparse
  have sub : D.remaining R T⊆partite (h+1+s) n (h+1) := fun _ hf => rank (mem_filter.mp hf).1
  obtain ⟨Y,part,counts,balanced⟩ := thin n hn _ sub
  refine ⟨Y,part,?_,by simpa only [Nat.add_sub_cancel] using balanced⟩
  intro e face good healthy
  have count : D.cutoff≤(D.poolCount R T e:ℝ) := le_of_not_gt
    (fun low => healthy (mem_filter.mpr ⟨face,good,low⟩))
  let rt := e.image Prod.fst
  have rk : rt.card=h+1 := (mem_partite.mp face).2
  let order := partiteRootOrder D.positive rt e
  have raw := counts rt rk order (partiteRootOrder_part D.positive rt e) (by
    change pStar/2*(n:ℝ)^(s*d)≤(D.poolCount R T e:ℝ)
    convert count using 1
    simp only [cutoff,density,Nat.add_sub_cancel_left,pStar,d]
    ring)
  rw [show univ.map order=e from partiteRootOrder_image D.positive rt rk face rfl] at raw
  change 2*terminalBeta (h+1) s ρ*(n:ℝ)^s ≤ _ at raw
  have cost := (sparse e face).trans (mul_le_mul_of_nonneg_right tol (by positivity))
  linarith only [raw,central_restriction (q:=h+1+s) (r:=h+1) Z Y e,cost]


/-- A closed installation supplies the complete preparation for precover and
bulk. The activation contract is on all of the physical reserve before thinning. -/
theorem closed_installed (h s : ℕ) (hs : 0<s) {ρ : ℝ} (hp : 0<ρ) :
    ∃ N : ℕ,∀ n≥N,∀ (D : PartiteDamage (h+1+s) h n),D.ρ=ρ →
    ∀ {lam : ℕ},0<lam → ∀ {O : Set (Finset (Fin (h+1+s) × Fin n))} {m : (Finset (Fin (h+1+s) × Fin n))→ℕ}
      {Z R T A layers : Finset (Finset (Fin (h+1+s) × Fin n))} {overloaded : (Finset (Fin (h+1+s) × Fin n))→Prop} {ζ γ κ χ η : ℝ},
    Robust.Instance (partite (h+1+s) n) (Robust.partClasses (h+1+s) n) (h+1+s) (h+1) lam n ζ O m Z →
    D.H⊆partite (h+1+s) n (h+1) → D.defects=Robust.defects O (partite (h+1+s) n (h+1)) m lam →
    initialHoles (partite (h+1+s) n) O (h+1)⊆R → ∅∉R → (D.rule T overloaded κ χ η).closed R →
    0≤γ → 0≤κ → 2^h*κ≤γ^(h+1+1) → 0≤η → η≤γ^(h+1+1) → ζ≤terminalBeta (h+1) s ρ →
    (∀ C∈partite (h+1+s) n h,(degree (D.H∩Bulk.Partite.full (h+1) O m lam) C:ℝ)≤γ*n) →
    Disjoint A (D.remaining R T) → (∀ f∈A,0 < m f) →
    (∀ C∈partite (h+1+s) n h,ζ*n+degree A C≤γ*n) →
    layers⊆partite (h+1+s) n (h+1+s) → (∀ e∈partite (h+1+s) n (h+1), ζ*(n:ℝ)^s+degree layers e≤γ*(n:ℝ)^s ∧
      (degree layers e:ℝ)≤terminalBeta (h+1) s ρ*(n:ℝ)^s/2) →
    (∀ L⊆D.remaining R T,Robust.Balanced (h+1+s) (h+1) n (fun e=>if e∈L then 1 else 0) →
      ∃ W⊆layers \ Z,RefinedAbsorption.IsDecomposition (h+1+s) (h+1) (A∪L) W) →
    Nonempty (Precover.Partite.Installed (h+1+s) (h+1) n ζ γ (terminalBeta (h+1) s ρ) (2*((h+1:ℕ)+2:ℝ)) O m Z layers) := by
  obtain ⟨N,thin⟩ := terminal_reserve h s hs hp
  refine ⟨N,?_⟩
  intro n hn D density lam positive O m Z R T A layers overloaded ζ γ κ χ η host rank defects initial
    empty closed gnn hk cap hη tiny tol sparse apart affordable aLoad sampled lLoad activate
  obtain ⟨Y,part,supply,balanced⟩ := thin n hn D density R T Z ζ tol rank (fun e he => by
    simpa only [Nat.add_sub_cancel_left] using host.forbidden_degree e he)
  have eq := D.remaining_eq host rank defects R T
  rw [union_eq_right.mpr initial] at eq
  have xsub : D.remaining R T⊆D.H∩Bulk.Partite.full (h+1) O m lam := by
    rw [eq]; exact filter_subset ..
  have live (f : (Finset (Fin (h+1+s) × Fin n))) (hf : f∈D.remaining R T) : Survives R f := (mem_filter.mp (eq ▸ hf)).2.1
  have yrank : Y⊆partite (h+1+s) n (h+1) := part.trans (xsub.trans (inter_subset_left.trans rank))
  refine ⟨{
    good := terminalGood (h+1) R
    A := A
    Y := Y
    damage := D.damaged R T
    goodSub := ?_
    emptyGood := ?_
    down := ?_
    removed := ?_
    damageRank := filter_subset ..
    damageGood := fun _ hf => (mem_filter.mp hf).2.1
    damageSparse := ?_
    reserveRank := yrank
    reserveGood := ?_
    reservePositive := ?_
    reserveSparse := ?_
    discrepancy := by simpa only [Nat.add_sub_cancel] using balanced
    apart := apart.mono_right part
    affordable := affordable
    absorberLoad := ?_
    sampledRank := sampled
    sampledLoad := ?_
    sampledReserveLoss := ?_
    supply := ?_
    activate := fun L inc => activate L (inc.trans part) }⟩
  · intro S hv
    apply (initial_survives host.downward hv.1 (fun _ ht => Bulk.Partite.downward hv.2.1 ht)).mp
    exact fun B hb => hv.2.2 B (initial hb)
  · refine ⟨by simp,by simp [mem_partite],?_⟩
    intro S hS sub
    exact empty (subset_empty.mp sub ▸ hS)
  · intro I good S sub
    exact ⟨(card_le_card sub).trans_lt good.1,Bulk.Partite.downward good.2.1 sub,fun B hb bS => good.2.2 B hb (bS.trans sub)⟩
  · intro C good size i
    exact (D.closed_extension_loss closed hk O (fun S hs=>(host.legal S hs).2) C good size i).trans (mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg _))
  · intro C size
    exact (D.closed_damage_degree closed hη C (by omega)).trans (mul_le_mul_of_nonneg_right tiny (Nat.cast_nonneg _))
  · intro f hf S sub
    exact ⟨(card_lt_card sub).trans_eq (mem_partite.mp (yrank hf)).1,
      Bulk.Partite.downward (yrank hf) sub.subset,
      fun B hb partB => live f (part hf) B hb (partB.trans sub.subset)⟩
  · intro f hf
    exact (mem_filter.mp (mem_inter.mp (xsub (part hf))).2).2.2.symm ▸ positive
  · intro C size
    by_cases legal : C∈partite (h+1+s) n h
    · exact (Nat.cast_le.mpr (degree_mono (part.trans xsub) C)).trans (sparse C legal)
    · have gone : star Y C=∅ := eq_empty_iff_forall_notMem.mpr (by
        intro e he
        obtain ⟨yes,sub⟩ := mem_filter.mp he
        apply legal
        simpa only [show C.card=h by omega] using Bulk.Partite.downward (yrank yes) sub)
      change ((star Y C).card:ℝ)≤_
      rw [gone,card_empty,Nat.cast_zero]
      positivity
  · simpa only [Nat.add_sub_cancel] using aLoad
  · intro e he; simpa only [Nat.add_sub_cancel_left] using (lLoad e he).1
  · intro e he; simpa only [Nat.add_sub_cancel_left] using (lLoad e he).2
  · intro e he good healthy; simpa only [Nat.add_sub_cancel_left] using supply e he good healthy

end DesignThresholds.ReservePattern.PartiteDamage
