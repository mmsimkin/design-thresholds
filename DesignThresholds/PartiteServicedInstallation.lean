module

public import DesignThresholds.PartiteClosedPreparation
public import DesignThresholds.PartiteSwitchHistory
public import DesignThresholds.TerminalInstallation

@[expose] public section

/-! At a serviced terminal state the physical ticket roots determine the
balanced packing. The retained role choices and listed arms then activate
the absorber on the same surviving reserve as the closure and thinning. -/
noncomputable section
namespace DesignThresholds.ReservePattern.PartiteDamage
open Finset Filter Cascade Switch Shared Bulk.Partite
open OrdinaryDamage (terminalBeta terminalBeta_pos)
open scoped Classical

theorem serviced_installation (h s : ℕ) (sp : 0<s) {ρ ζ γ : ℝ}
    (hp : 0<ρ) (pos : 0≤γ) (ζγ : ζ<γ) (ζβ : ζ≤terminalBeta (h+1) s ρ) :
    let q := h+1+s
    let r := h+1
    ∀ᶠ n : ℕ in atTop, ∀ (D : PartiteDamage q h n), D.ρ=ρ →
      ∀ {lam : ℕ}, 0<lam →
      ∀ {O : Set (Finset (Vertex q n))} {m : Finset (Vertex q n)→ℕ}
        {Z R T A₀ layers : Finset (Finset (Vertex q n))}
        {overloaded : Finset (Vertex q n)→Prop} {κ χ η μ b₀ : ℝ},
      Robust.Instance (partite q n) (Robust.partClasses q n) q r lam n ζ O m Z →
      D.H⊆partite q n r → D.defects=Robust.defects O (partite q n r) m lam →
      initialHoles (partite q n) O r⊆R → ∅∉R → (D.rule T overloaded κ χ η).closed R →
      0≤κ → 2^h*κ≤γ^(r+1) → 0≤η → η≤γ^(r+1) → 2*q*ρ≤γ → ζ+b₀+2*q*μ≤γ →
      layers⊆partite q n q → (∀ f∈partite q n r,(degree layers f:ℝ)≤(n:ℝ)^(1/3:ℝ)) →
      A₀⊆full r O m lam → Disjoint A₀ (D.remaining R T) → (∀ I∈partite q n h,(degree A₀ I:ℝ)≤b₀*n) →
      ∀ {A : Type*} [Fintype A] [DecidableEq A] [Zero A] {sw : Switch.Pattern q r A}
        {x : Finset (Vertex q n)→Mask.Outcome (Mask.Palette q r)} {S : Finset (Role sw × Finset (Vertex q n))}
        {N : ℕ} {D₀ ν C : ℝ}
        {draw : Prepared univ (powersetCard r) (Mask.Partite.host q r (full r O m lam) Z x) S N D₀ ν C}
        (history : PhysicalHistory draw n) {U : Type*} [Fintype U] [DecidableEq U] (idx : U ↪ Fin history.visits.length)
        (blocks : U → Finset (Vertex q n)),
      (∀ i,univ.map (history.visits.get (idx i)).g=blocks i) →
      (∀ v∈history.visits,v.faces r⊆Mask.Partite.vertices (full r O m lam) x) →
      Disjoint (A₀∪D.remaining R T) (Mask.Partite.vertices (full r O m lam) x) →
      (∀ I∈partite q n h, (degree (Mask.Partite.vertices (full r O m lam) x) I:ℝ)≤2*q*μ*n ∧
        (degree (D.H∩full r O m lam) I:ℝ)≤2*q*ρ*n) →
      (∀ i,∀ a : Arm q r,(history.visits.get (idx i)).row sw (.inr a)∈layers \ Z) →
      (∀ i,roleSample (Mask.Partite.host q r (full r O m lam) Z x) S i⊆layers \ Z) →
      (∀ L⊆D.remaining R T, Robust.Balanced q r n (fun e=>if e∈L then 1 else 0) →
        ∃ on : Finset U, Matching (fun i=>(blocks i).powersetCard r) on ∧
          covered (fun i=>(blocks i).powersetCard r) on=A₀∪L) →
      Nonempty (Precover.Partite.Installed q r n ζ γ (terminalBeta r s ρ) (2*(r+2:ℝ)) O m Z layers) := by
  dsimp only
  obtain ⟨N,enough⟩ := closed_installed h s sp hp
  have bp := terminalBeta_pos (r:=h+1) (s:=s) hp
  filter_upwards [eventually_ge_atTop N,OrdinaryDamage.sample_margin s sp (sub_pos.mpr ζγ),
    OrdinaryDamage.sample_margin s sp (half_pos bp)] with n hn gap reserve
  intro D eq lam hl O m Z R T A₀ layers overloaded κ χ η μ b₀ host rank defects holes empty closed hk κsmall
    he ηsmall ρsmall room legal load original apart rootLoad A _ _ _ sw x S N D₀ ν C draw history U _ _ idx blocks
    order mask clear histLoad arms roles provided
  let M := Mask.Partite.vertices (full (h+1) O m lam) x
  have direct := Switch.Partite.template_absorber history idx A₀ (D.remaining R T) layers apart mask clear arms roles (by
    intro L sub bal
    obtain ⟨on,pack,cov⟩ := provided L sub bal
    have bd (i : U) : (history.visits.get (idx i)).rootFaces (h+1)=(blocks i).powersetCard (h+1) :=
      congrArg (powersetCard (h+1)) (order i)
    exact ⟨on,by simpa only [bd] using pack,by simpa only [bd] using cov⟩)
  obtain ⟨sep,sub,serve⟩ := direct
  let finalA := ((univ.biUnion draw.K)∪univ.biUnion (fun i : U=>(history.visits.get (idx i)).faces (h+1)))∪A₀
  change finalA⊆A₀∪M at sub
  have affordable (f) (hf : f∈finalA) : 0 < m f := by
    have reg := (union_subset original (filter_subset ..) : A₀∪M ⊆ full (h+1) O m lam) (sub hf)
    exact (mem_filter.mp reg).2.2.symm ▸ hl
  have count (I) (legalI : I∈partite (h+1+s) n h) : ζ*n+degree finalA I≤γ*n := by
    have bound : (degree (A₀∪M) I:ℝ) ≤ degree A₀ I+degree M I := by
      unfold degree;rw [filter_union];exact_mod_cast card_union_le ..
    have raw := (Nat.cast_le (α:=ℝ).mpr (degree_mono sub I)).trans bound
    have maskLoad := (histLoad I legalI).1
    change (degree M I:ℝ)≤_ at maskLoad
    linarith only [raw,rootLoad I legalI,maskLoad,mul_le_mul_of_nonneg_right room (Nat.cast_nonneg n)]
  apply enough n hn D eq hl host rank defects holes empty closed pos hk κsmall he ηsmall ζβ
    (fun I hi=>(histLoad I hi).2.trans (mul_le_mul_of_nonneg_right ρsmall (Nat.cast_nonneg n))) sep affordable
    count legal _ serve
  intro f hf
  constructor <;> linarith only [load f hf,gap,reserve]

end DesignThresholds.ReservePattern.PartiteDamage
