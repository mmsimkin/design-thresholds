module

public import DesignThresholds.PartiteTicketSafety
public import DesignThresholds.PartiteTicketAccount
public import DesignThresholds.PartiteClosedTickets
public import DesignThresholds.PartitePhysicalCascade

@[expose] public section

/-! Partite runtime configuration and no-refusal prices. -/
noncomputable section
namespace DesignThresholds.Switch.Partite.Run
open Finset Shared Cascade ReservePattern PartiteLift PartiteLift.Flat Template.TopPlacement
open OrdinaryDamage.Archive (lowSum)
open scoped Classical
set_option synthInstance.maxSize 512
variable {q h n b M : ℕ} {A : Type} [Fintype A] [DecidableEq A] [Zero A]
variable {p : PlacementPlan q h b} {e : Data q (h+1) n A}

structure Setup (p : PlacementPlan q h b) (e : Data q (h+1) n A) (M : ℕ) where
  D : PartiteDamage q h n
  O : Set (Physical q n)
  m : Physical q n→ℕ
  lam : ℕ
  ζ : ℝ
  κ : ℝ
  χ : ℝ
  η : ℝ
  ε : ℝ
  δ : ℝ
  base : ℝ
  σ : ℝ
  φ : ℝ
  original : Finset (Physical q n)
  Y : Finset (Physical q n)
  blocks : Finset (Physical q n)
  fixed : Finset (Physical q n)
  host : Robust.Instance (partite q n) (Robust.partClasses q n) q (h+1) lam n ζ O m e.Z
  forbidden : Robust.defects O (partite q n (h+1)) m lam⊆fixed
  full : e.full=Bulk.Partite.full (h+1) O m lam
  regular : original⊆e.full
  rq : h+1<q
  large : p.N≤n
  ep : 0<ε
  scale : 1≤ε*n
  ds : δ≤p.δ
  es : ε≤p.ε
  kn : 0≤κ
  lowRoom : (2:ℝ)^h*κ≤δ
  topRoom : base+χ≤δ
  fixedCap : ∀I∈partite q n h,(degree fixed I:ℝ)≤base*n
  mp : 0<M
  limit : 2*p.retPrice*(q.choose (h+1))≤M
  serve : ∀L⊆original,Flat.admissible q (h+1) n L →
      ∃chosen⊆blocks,Matching (powersetCard (h+1)) chosen ∧ covered (powersetCard (h+1)) chosen=L∪Y

namespace Setup
variable (z : Setup p e M)
def initial := initialHoles (partite q n) z.O (h+1)
abbrev Local (R T : Finset (Physical q n)) := LocalState p z.original z.Y z.blocks (z.D.remaining R T)
  (z.fixed∪T) (PartiteDamage.terminalGood (h+1) R) z.ε
abbrev Arc (R T : Finset (Physical q n)) (hist : e.History) := PartiteDamage.Archive z.D z.κ z.χ z.η z.initial R T (RoleHistory.over_on hist z.σ)

def Protected : Prop := ∀ (R T : Finset (Physical q n)) (hist : e.History) (a f : ℕ),z.Arc R T hist →
    hist.visits.length≤a → (f:ℝ)≤z.φ*(n:ℝ)^(h+1) →
    (a:ℝ)≤2*(p.basePrice*z.ε*(n:ℝ)^(h+1)+p.retPrice*f) →
    (T.card:ℝ)≤f+a*(q.choose (h+1):ℝ)/M → ∅∉R

theorem protected_of_prices {ξ B low top : ℝ} (kp : 0<z.κ) (cp : 0<z.χ) (xp : 0≤ξ) (zp : 0≤z.ζ)
    (zk : q*z.ζ≤z.κ) (scale : 1≤z.κ*n) (sp : 0<z.σ) (bb : 0≤B) (dp : 0≤e.D) (vp : 0≤e.ν) (cc : 0≤e.C)
    (slots : (e.N:ℝ)≤(n:ℝ)^(h+1)) (rate : e.D≤B*(n:ℝ)^(q-(h+1)))
    (defects : z.D.defects=Robust.defects z.O (partite q n (h+1)) z.m z.lam)
    (good : ¬partiteDamageFailure q h n z.κ z.η z.χ z.ζ ξ z.D.ρ z.D.H)
    (budget : lowSum h z.κ*low+(h+1).factorial/(z.κ^h*z.χ)*top<1)
    (prices : ∀ a f t : ℝ,f≤z.φ → a≤2*p.basePrice*z.ε+2*p.retPrice*f → t≤f+a*(q.choose (h+1):ℝ)/M →
      q*2^q*z.ζ+RoleHistory.price e.sw e.C B z.σ*(e.ν+a)+ξ≤low ∧ t≤top) : z.Protected := by
  intro R T hist a f arch visits fails attempts ret
  let N := (n:ℝ)^(h+1)
  have pos : 0<N := pow_pos (Nat.cast_pos.mpr z.D.positive) _
  have maxA : (a:ℝ)/N ≤ 2*p.basePrice*z.ε+2*p.retPrice*(f/N) := by
    rw [div_le_iff₀ pos]
    calc (a:ℝ) ≤ _ := attempts
         _ = _ := by field_simp;ring
  have maxT : (T.card:ℝ)/N ≤ f/N+a/N*(q.choose (h+1):ℝ)/M := by
    rw [div_le_iff₀ pos]
    calc (T.card:ℝ) ≤ _ := ret
         _ = _ := by field_simp
  obtain ⟨l,t⟩ := prices _ _ _ ((div_le_iff₀ pos).mpr fails) maxA maxT
  exact PartiteDamage.Archive.physical_nonempty hist z.host arch z.rq.le z.D.positive kp cp xp zp zk scale sp bb dp vp cc
    (fun Q hQ=>(mem_partite.mp (mem_filter.mp hQ).1).1) slots rate defects good budget visits l t

end Setup
end DesignThresholds.Switch.Partite.Run
