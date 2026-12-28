module

public import DesignThresholds.RankOneCertificate
public import DesignThresholds.RankOneClosure
public import DesignThresholds.PartiteServicedInstallation
public import DesignThresholds.PartiteSources

@[expose] public section

/-! Activation from a completed rank-one service on its actual tested
arm lists. The remaining reserve is the original flexible set minus
retired singletons, including the previously tested failures. -/
noncomputable section
namespace DesignThresholds.RankOne
open Finset Bulk.Partite Shared Switch ArmLists Filter Cascade ReservePattern Precover Precover.Partite
open scoped Classical
set_option synthInstance.maxSize 512
variable {q n : ℕ} {A : Type} [Fintype A] [DecidableEq A] [Zero A]

theorem full_away {O : Set (Face q n)} {m : Face q n→ℕ} {lam : ℕ} (empty : ∅∈O) :
    ∀f∈partite q n 1,f∉Robust.defects O (partite q n 1) m lam → f∈full 1 O m lam := by
  intro f hf fresh
  have good : Robust.GoodFace O f := by
    intro S sub
    have small := (card_lt_card sub).trans_eq (mem_partite.mp hf).1
    exact (card_eq_zero.mp (by omega : S.card=0)).symm ▸ empty
  exact mem_filter.mpr ⟨hf,good,by_contra (fun ne=>fresh (mem_filter.mpr ⟨hf,good,ne⟩))⟩

set_option maxHeartbeats 1400000 in
theorem terminal {A : Type} [Fintype A] [DecidableEq A] [Zero A] (s : ℕ) (sp : 0<s) {ρ ζ γ : ℝ}
    (rp : 0<ρ) (gn : 0≤γ) (gap : ζ<γ) (beta : ζ≤OrdinaryDamage.terminalBeta 1 s ρ) :
    ∀ᶠ n : ℕ in atTop,∀ {lam B M : ℕ} {κ χ θ μ : ℝ},0<lam → 0≤κ → κ≤γ^2 → 2*((1+s:ℕ):ℝ)*ρ≤γ → ζ+θ+2*((1+s:ℕ):ℝ)*μ≤γ →
    ∀ {O : Set (Face (1+s) n)} {m : Face (1+s) n→ℕ} {Z : Finset (Face (1+s) n)},
    Robust.Instance (partite (1+s) n) (Robust.partClasses (1+s) n) (1+s) 1 lam n ζ O m Z →
    ∀ (sw : Switch.Pattern (1+s) 1 A) (x : Face (1+s) n→Mask.Outcome (Mask.Palette (1+s) 1))
      (H : Finset (Fin (Fintype.card (Role sw)) × Face (1+s) n)) (F : ArmState.Bits (1+s) n),
    let f := full 1 O m lam
    let Y := Mask.Partite.fullReserve f x
    let mask := Mask.Partite.vertices f x
    let defects := Robust.defects O (partite (1+s) n 1) m lam
    let allowed := Mask.Partite.host (1+s) 1 f Z x
    let raw := Mask.reserve x∩partite (1+s) n 1
    Disjoint mask Y → ¬partiteDamageFailure (1+s) 0 n κ (γ^2) χ ζ 1 ρ raw →
    (∀I∈partite (1+s) n 0,(degree mask I:ℝ)≤2*((1+s:ℕ):ℝ)*μ*n ∧ (degree Y I:ℝ)≤2*((1+s:ℕ):ℝ)*ρ*n) →
    0<n → allInstalled H F⊆partite (1+s) n (1+s) →
    (∀f∈partite (1+s) n 1,(degree (allInstalled H F) f:ℝ)≤(n:ℝ)^(1/3:ℝ)) →
    ∀ {N : ℕ} {D ν C : ℝ}
      (draw : Prepared univ (powersetCard 1) allowed (Sources.decoded sw H) N D ν C),
    Completed (⟨sw,f,Z,x,Sources.decoded sw H,N,D,ν,C,draw⟩ : ArmData (1+s) n A) B M Y (mask∪defects) χ θ F →
    Nonempty (Installed (1+s) 1 n ζ γ (OrdinaryDamage.terminalBeta 1 s ρ) (2*(1+2:ℝ)) O m Z (allInstalled H F)) := by
  filter_upwards [PartiteDamage.serviced_installation 0 s sp rp gn gap beta] with n install
  simp only [Nat.zero_add,Nat.cast_one] at install
  intro lam B M κ χ θ μ hl kn ks ρsmall room O m Z host sw x H F f Y mask defects allowed raw sep damage load np legal sparse N D ν C draw done
  obtain ⟨k,state,fee,cost,vis,idx,saved⟩ := done
  let T := retirements (1+s) n M state.ledger.tried state.ledger.failed
  let d : PartiteDamage (1+s) 0 n := ⟨np,raw,defects,ρ⟩
  have rank : d.H⊆partite (1+s) n 1 := inter_subset_right
  have rawY : d.H∩f=Y := by
    ext e
    change e∈(Mask.reserve x∩partite (1+s) n 1)∩f ↔ e∈f∩Mask.reserve x
    simp only [mem_inter]
    have sub : e∈f → e∈partite (1+s) n 1 := fun h=>(mem_filter.mp h).1
    tauto
  have holes := PartiteDamage.rank_one_initial host.empty_good
  have remaining : d.remaining ∅ T=Y \ T := by
    have h := d.remaining_eq host rank rfl ∅ T
    rw [holes,union_empty] at h
    rw [h,rawY]
    ext e; simp [Survives]
  have zero : (∅ : Face (1+s) n)∈partite (1+s) n 0 := by simp [mem_partite]
  have defSize : (d.defects.card:ℝ)≤ζ*n := by simpa only [degree,empty_subset,filter_true] using host.sparse ∅ zero
  have close := d.rank_one_closed T (fun _=>False) kn le_rfl fee defSize id damage
  have fullA : state.ledger.snap.aux⊆f := by
    intro e he
    exact full_away host.empty_good e (state.ledger.snap.snapshot.rank (mem_union_left _ he))
      (fun bad=>disjoint_left.mp state.ledger.snap.avoid he (mem_union_left _ (mem_union_right _ bad)))
  apply install d rfl hl host rank rfl (holes ▸ Subset.rfl) (notMem_empty _) close kn (by simpa using ks)
    (sq_nonneg γ) le_rfl ρsmall room legal sparse fullA (remaining ▸ state.ledger.snap.snapshot.disjoint) _ state.history idx (fun i=>i.val)
  · exact fun i=>(saved i).1
  · exact vis
  · rw [remaining]
    exact disjoint_union_left.mpr ⟨state.ledger.snap.avoid.mono_right (subset_union_left.trans subset_union_left),
      sep.symm.mono_left sdiff_subset⟩
  · intro I hi
    change (degree mask I:ℝ)≤_ ∧ (degree (d.H∩f) I:ℝ)≤_
    rw [rawY];exact load I hi
  · exact fun i a=>Sources.sampled_arms H F Z ((saved i).2 a)
  · exact Sources.sampled_roles sw allowed Z (disjoint_left.mpr (fun {Q} h=> (mem_filter.mp h).2.1)) H F
  · intro L sub bal
    obtain ⟨b,hb,dec⟩ := state.ledger.snap.snapshot.serve L (remaining ▸ sub) bal
    obtain ⟨pack,cover⟩ := Template.decomp_matching dec
    obtain ⟨on,_,yes,eq⟩ := Template.lift_block_matching univ (fun i : ↥state.ledger.snap.blocks=>i.val)
      (powersetCard 1) b (fun {Q} h=>mem_image.mpr ⟨⟨Q,hb h⟩,mem_univ _,rfl⟩) pack
    exact ⟨on,yes,eq.trans cover⟩
  · intro I hI
    obtain rfl := card_eq_zero.mp (mem_partite.mp hI).1
    simpa only [degree,empty_subset,filter_true] using cost

end DesignThresholds.RankOne
