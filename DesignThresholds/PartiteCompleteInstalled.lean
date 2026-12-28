module

public import DesignThresholds.PartiteRunFrame
public import DesignThresholds.PartiteServicedInstallation
public import DesignThresholds.PartiteSources

@[expose] public section

/-! A completed installation has one serviced switch for every current
physical ticket. Transfer the packed tickets to those distinct visit positions. -/
noncomputable section
namespace DesignThresholds.Switch.Partite.Run.Setup
open Finset Filter Shared Cascade ReservePattern PartiteLift Bulk.Partite ArmLists Precover Precover.Partite
open OrdinaryDamage (terminalBeta terminalBeta_pos)
open scoped Classical
set_option synthInstance.maxSize 512
variable {A : Type} [Fintype A] [DecidableEq A] [Zero A]

theorem complete_installed (h s : ℕ) (sp : 0<s) {ρ ζ γ : ℝ}
    (rp : 0<ρ) (gp : 0≤γ) (gap : ζ<γ) (tiny : ζ≤terminalBeta (h+1) s ρ) :
    let q := h+1+s
    let r := h+1
    ∀ᶠ n : ℕ in atTop,∀ {m M : ℕ} {p : PlacementPlan q h m} {e : Data q r n A} (z : Setup p e M),
      z.D.ρ=ρ → z.ζ=ζ → 0<z.lam → z.D.H⊆partite q n r →
      z.D.defects=Robust.defects z.O (partite q n r) z.m z.lam →
      (2:ℝ)^h*z.κ≤γ^(r+1) → 0≤z.η → z.η≤γ^(r+1) → 2*q*ρ≤γ →
      ∀ {μ : ℝ}, ζ+(p.A+p.absL h)*z.ε+2*q*μ≤γ →
      Mask.Partite.vertices e.full e.x⊆z.fixed → Disjoint (Mask.Partite.vertices e.full e.x) (z.D.H∩e.full) →
      (∀I∈partite q n h,(degree (Mask.Partite.vertices e.full e.x) I:ℝ)≤2*q*μ*n ∧ (degree (z.D.H∩e.full) I:ℝ)≤2*q*ρ*n) →
      ∀ (H : Finset (Fin (Fintype.card (Role e.sw)) × Physical q n)) (F : Finset (Bit (Physical q n) (Physical q n))),
      e.H=Sources.decoded e.sw H → allInstalled H F⊆partite q n q →
      (∀f∈partite q n r,(degree (allInstalled H F) f:ℝ)≤(n:ℝ)^(1/3:ℝ)) → z.Complete F →
      Nonempty (Installed q r n ζ γ (terminalBeta r s ρ) (2*(r+2:ℝ)) z.O z.m e.Z (allInstalled H F)) := by
  dsimp only
  filter_upwards [PartiteDamage.serviced_installation h s sp rp gp gap tiny] with n install
  intro m M p e z density zeta lam rank defects ksmall ηn ηsmall ρsmall μ room maskFixed sep ridges H F sampled legal load done
  obtain ⟨R,T,st,hist,initial,empty,closed,masked,idx,arms⟩ := done
  obtain ⟨pack,_,auxLegal,safe⟩ := st.current z.rq.le z.serve
  have original : st.auxiliary⊆Bulk.Partite.full (h+1) z.O z.m z.lam := by
    intro f hf
    have good : Robust.GoodFace z.O f := by
      intro C sub
      obtain ⟨small,rank,live⟩ := (safe f hf).1 C sub
      exact (initial_survives z.host.downward small (fun _ sub=>Bulk.Partite.downward rank sub)).mp
        (fun b hb=>live b (initial hb))
    exact mem_filter.mpr ⟨auxLegal hf,good,by_contra fun neq=>(safe f hf).2
      (mem_union_left _ (z.forbidden (mem_filter.mpr ⟨auxLegal hf,good,neq⟩)))⟩
  have auxBudget (I) (legalI : I∈partite (h+1+s) n h) : (degree st.auxiliary I:ℝ)≤((p.A+p.absL h)*z.ε)*n := by
    have sz := (mem_partite.mp legalI).1
    have bound := st.support_degree z.rq z.large z.ep z.scale I sz.le
    rw [sz,show h+1-h=1 by omega,pow_one] at bound
    exact (Nat.cast_le (α:=ℝ).mpr (degree_mono subset_union_left I)).trans bound
  have finish := fun (draw : Prepared univ (powersetCard (h+1))
      (Mask.Partite.host (h+1+s) (h+1) (Bulk.Partite.full (h+1) z.O z.m z.lam) e.Z e.x)
      e.H e.N e.D e.ν e.C) => install z.D density lam (zeta ▸ z.host) rank defects initial empty closed z.kn ksmall ηn ηsmall
    ρsmall room legal load original pack.disjoint auxBudget (sw:=e.sw) (draw:=draw) (U:=↥st.tickets)
  rw [←z.full] at finish
  apply finish e.draw hist idx (fun t=>t.val.2.2) (fun t=>(arms t).1) masked _ ridges
    (fun t a=>Sources.sampled_arms H F e.Z ((arms t).2 a))
  · intro i
    rw [sampled]
    exact Sources.sampled_roles e.sw _ e.Z (disjoint_left.mpr (fun _ hb=>(mem_filter.mp hb).2.1)) H F i
  · intro L sub balanced
    obtain ⟨chosen,incl,matching,cover⟩ := pack.leftovers L sub balanced
    obtain ⟨on,_,yes,eq⟩ := Template.lift_block_matching univ (fun i : ↥st.tickets=>i.val)
      (fun t : Flat.Ticket (h+1+s) n=>t.2.2.powersetCard (h+1)) chosen
      (fun {t} ht=>mem_image.mpr ⟨⟨t,incl ht⟩,mem_univ _,rfl⟩) matching
    exact ⟨on,yes,eq.trans cover⟩
  · apply disjoint_union_left.mpr
    refine ⟨disjoint_left.mpr (fun f hf hit=>(safe f hf).2 (mem_union_left _ (maskFixed hit))),?_⟩
    apply sep.symm.mono_left
    intro f hf
    exact mem_inter.mpr ⟨(mem_filter.mp hf).1,z.regular (st.inside hf)⟩

end DesignThresholds.Switch.Partite.Run.Setup
