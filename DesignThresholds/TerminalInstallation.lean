module

public import DesignThresholds.ClosedPreparation
public import DesignThresholds.PhysicalSwitchAbsorber
public import DesignThresholds.ClosureRepair

@[expose] public section

/-! From a serviced terminal template to the finite ordinary installation event. -/
noncomputable section
namespace DesignThresholds.ReservePattern.OrdinaryDamage
open Finset Filter Cascade Template.TopPlacement Switch Shared
open scoped Classical

theorem sample_margin (s : ℕ) (hs : 0<s) {δ : ℝ} (hd : 0<δ) :
    ∀ᶠ n : ℕ in atTop,(n:ℝ)^(1/3:ℝ) ≤ δ*(n:ℝ)^s := by
  have gap : 0<(s:ℝ)-1/3 := by
    have : (1:ℝ) ≤ s := by exact_mod_cast hs
    linarith
  have decay := (tendsto_rpow_neg_atTop gap).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [decay.eventually_le_const hd,eventually_ge_atTop (1:ℕ)] with n cap hn
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have le := mul_le_mul_of_nonneg_right cap (pow_nonneg np.le s)
  change (n:ℝ)^(-((s:ℝ)-1/3))*(n:ℝ)^s≤_ at le
  rw [←Real.rpow_natCast,←Real.rpow_add np,show -((s:ℝ)-1/3)+s=1/3 by ring] at le
  simpa only [Real.rpow_natCast] using le

/-- All deterministic conditions supplied by a final snapshot, its live ticket
visits and the common mask. Only the sampled-union degree is tested against
n^(1/3). The cutoff in n is uniform in the entire terminal history. -/
theorem serviced_installation (h s : ℕ) (hs : 0<s) {ρ ζ γ : ℝ}
    (hp : 0<ρ) (ζγ : ζ<γ) (ζβ : ζ≤terminalBeta (h+1) s ρ) :
    ∀ᶠ n : ℕ in atTop,∀ (D : OrdinaryDamage (h+1+s) h n),D.ρ=ρ →
    ∀ {lam : ℕ},0<lam → ∀ {O : Set (LowerSet n)} {m : LowerSet n→ℕ}
      {Z R T mask layers : Finset (LowerSet n)} {overloaded : LowerSet n→Prop} {κ χ η μ ε : ℝ},
    Robust.Instance (ordinary n) {univ} (h+1+s) (h+1) lam n ζ O m Z →
    D.H⊆ordinary n (h+1) → D.defects=Robust.defects O (ordinary n (h+1)) m lam →
    initialHoles (ordinary n) O (h+1)⊆R → ∅∉R → (D.rule T overloaded κ χ η).closed R →
    0≤κ → 2^h*κ≤γ^(h+1+1) → 0≤η → η≤γ^(h+1+1) → 2*ρ≤γ →
    mask⊆Switch.plus (h+1) O m lam → Disjoint mask (D.H∩Switch.plus (h+1) O m lam) →
    (∀ C∈ordinary n h,(degree mask C:ℝ)≤2*μ*n ∧ (degree (D.H∩Switch.plus (h+1) O m lam) C:ℝ)≤2*ρ*n) →
    layers⊆ordinary n (h+1+s) → (∀ e∈ordinary n (h+1),(degree layers e:ℝ)≤(n:ℝ)^(1/3:ℝ)) →
    ∀ {b : ℕ} {p : DynamicPlan (h+1+s) h b} {original Y blocks : Finset (LowerSet n)}
      (snap : Snapshot p original Y blocks ε),
    ζ+p.cap h*ε+2*μ≤γ → snap.X=D.remaining R T → snap.good=liveComplex h R →
    mask∪D.defects⊆snap.forbidden →
    ∀ {A : Type*} [Fintype A] [DecidableEq A] [Zero A] {sw : Switch.Pattern (h+1+s) (h+1) A}
      {roleHost : Finset (LowerSet n)} {H : Finset (Role sw × LowerSet n)} {N : ℕ} {D₀ ν C : ℝ}
      {draw : RoleDraw sw roleHost H N D₀ ν C} (history : RoleHistory draw)
      (pos : ↥snap.state.tickets ↪ Fin history.visits.length),
    (∀ i : ↥snap.state.tickets,univ.map (history.visits.get (pos i)).g=i.val.2.2) →
    (∀ i : ↥snap.state.tickets,∀ a : Arm (h+1+s) (h+1),(history.visits.get (pos i)).row sw (.inr a)∈layers \ Z) →
    (∀ i,roleSample roleHost H i⊆layers \ Z) → (∀ B∈roleHost,B.card=h+1+s) → history.used⊆mask →
    Nonempty (Precover.Installed (h+1+s) (h+1) n ζ γ (terminalBeta (h+1) s ρ) O m Z layers) := by
  obtain ⟨N₀,terminal⟩ := closed_installed h s hs hp
  have bp := terminalBeta_pos (r:=h+1) (s:=s) hp
  filter_upwards [eventually_ge_atTop N₀,sample_margin s hs (sub_pos.mpr ζγ),sample_margin s hs (half_pos bp)]
    with n hn lowSample reserveSample
  intro D density lam positive O m Z R T mask layers overloaded κ χ η μ ε host rank defects initial
    empty closed hk recordCap hη damageCap reserveCap maskFull separated sparse layerRank layerLoad
    b p original Y blocks snap room xeq goodEq forbidden A _ _ _ sw roleHost H N D₀ ν C draw history
    pos ordered arms roles hostSize used
  let A₀ := snap.used.biUnion snap.state.absorbers.extra ∪ Y.biUnion snap.state.copies.copy
  obtain ⟨physical,legal,degreeA₀⟩ := snap.state.current (by omega)
  change PhysicalOrdinary _ _ _ snap.X A₀ snap.state.tickets at physical
  change ∀ f∈A₀,_ at legal
  change ∀ C : LowerSet n,C.card≤h → (degree (A₀∪snap.X) C:ℝ)≤_ ∧ _ at degreeA₀
  have fullA₀ (f : LowerSet n) (hf : f∈A₀) : f∈Switch.plus (h+1) O m lam := by
    obtain ⟨sz,allowed,good⟩ := legal f hf
    have fg : Robust.GoodFace O f := by
      intro I lt
      have small := (card_lt_card lt).trans_eq sz
      have inGood := good I lt.subset (by omega)
      rw [goodEq] at inGood
      apply (initial_survives host.downward small (fun _ _ => mem_ordinary.mpr rfl)).mp
      exact fun B mem => inGood.2 B (initial mem)
    refine mem_filter.mpr ⟨mem_ordinary.mpr sz,fg,?_⟩
    by_contra unusual
    exact allowed (forbidden (mem_union_right _ (defects ▸ mem_filter.mpr ⟨mem_ordinary.mpr sz,fg,unusual⟩)))
  have eq := D.remaining_eq host rank defects R T
  rw [union_eq_right.mpr initial] at eq
  have xsub : snap.X⊆D.H∩Switch.plus (h+1) O m lam := by rw [xeq,eq];exact filter_subset ..
  have off : Disjoint (A₀∪snap.X) mask := disjoint_union_left.mpr ⟨disjoint_left.mpr
    (fun f hf hit => (legal f hf).2.1 (forbidden (mem_union_left _ hit))),separated.symm.mono_left xsub⟩
  obtain ⟨apart,sub,activate⟩ := history.template_absorber snap.state.tickets pos A₀ snap.X mask layers Z _
    physical ordered arms roles hostSize (xsub.trans (inter_subset_left.trans rank)) used off
  let finalA := history.absorberFaces snap.state.tickets pos A₀
  change finalA⊆A₀∪mask at sub
  have affordable (f : LowerSet n) (hf : f∈finalA) : 0 < m f := by
    have full := (union_subset (fun t ht => fullA₀ t ht) maskFull) (sub hf)
    exact (mem_filter.mp full).2.2.symm ▸ positive
  have absorber (C : LowerSet n) (face : C∈ordinary n h) : ζ*n+degree finalA C≤γ*n := by
    have sz := mem_ordinary.mp face
    have cap := (degreeA₀ C sz.le).1
    rw [sz,show h+1-h=1 by omega,pow_one] at cap
    have aLoad := (Nat.cast_le.mpr (degree_mono (subset_union_left (s₂:=snap.X)) C)).trans cap
    have sumLoad : (degree (A₀∪mask) C:ℝ)≤degree A₀ C+degree mask C := by
      unfold degree; rw [filter_union]; exact_mod_cast card_union_le ..
    have both := (Nat.cast_le.mpr (degree_mono sub C)).trans sumLoad
    have room' := mul_le_mul_of_nonneg_right room (Nat.cast_nonneg n (α:=ℝ))
    linarith only [aLoad,both,(sparse C face).1,room']
  apply terminal n hn D density positive host rank defects initial empty closed hk recordCap hη damageCap ζβ
    (fun C face => (sparse C face).2.trans (mul_le_mul_of_nonneg_right reserveCap (Nat.cast_nonneg _)))
    (xeq ▸ apart) affordable absorber layerRank _ (xeq ▸ activate)
  intro f face
  have main := (layerLoad f face).trans lowSample
  have reserved := (layerLoad f face).trans reserveSample
  constructor <;> linarith only [main,reserved]

end DesignThresholds.ReservePattern.OrdinaryDamage
