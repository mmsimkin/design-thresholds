module

public import DesignThresholds.SwitchRootSafety
public import DesignThresholds.MachineClosure

@[expose] public section

/-! Supply of the role-and-arm installation on the concrete ordinary closing process. -/
noncomputable section
namespace DesignThresholds.Switch.Machine.ClosingSetup
open Finset Shared Cascade ReservePattern ReservePattern.OrdinaryDamage Template.TopPlacement
open scoped Classical
variable {q h n b M : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Zero A]
variable {D : OrdinaryDamage q h n} {p : DynamicPlan q h b} (z : ClosingSetup D p) (e : Data q h n A)
variable {original Y blocks : Finset (Site n)} {ε : ℝ}
variable (large : p.order≤n) (pos : 0<ε) (small : ε≤p.tolerance) (scale : 1≤ε*n)

local notation "P" => (policy e (z.callback (original:=original) (Y:=Y) (blocks:=blocks) (ε:=ε) (M:=M)))
local notation "machine" => (Snapshot.Control.Policy.machine (P) large pos small scale)

/-- Every pending ticket in an actual closed state has a full root and satisfies the
two physical overload tests. The constraint imposed on the overload cutoff is independent
of the number of attempted or subsequently cancelled tickets. -/
theorem safe {α : ℝ} (hp : 0<α) (cut : z.σ≤overloadTolerance e.sw hp)
    {O : Set (Site n)} {m : Site n→ℕ} {lam : ℕ} (down : ∀ I∈O,∀ S⊆I,S∈O)
    (originalHoles : initialHoles (ordinary n) O (h+1)⊆z.init)
    (originalDefects : Robust.defects O (ordinary n (h+1)) m lam ⊆z.fixed)
    (full : plus (h+1) O m lam⊆e.full) (st : State e p original Y blocks ε M)
    (good : z.Valid st) (c : st.Choice) :
    c.id.roots (h+1)⊆e.full ∧ ∀ S⊆c.id.2.2.2,S.card<h+1 →
      (degree st.context.1.used S:ℝ)≤overloadTolerance e.sw hp*(n:ℝ)^((h+1)-S.card) ∧
      (degree st.context.1.lost S:ℝ)≤overloadTolerance e.sw hp*(n:ℝ)^(q-S.card) := by
  obtain ⟨well,_,ban,_,_⟩ := good.sync c.running
  have init := originalHoles.trans (initial_persists good.archive.some.lower)
  have defect := originalDefects.trans (subset_union_left (s₂:=st.context.2.2))
  rw [←ban] at defect
  have prop := ticket_safe st.snap e.rq down init defect well
    (fun S rank live => ((D.rule _ _ _ _ _).after_closure good.closed S rank live).2.1)
    (st.book.gen.ticket_mem c.live)
  refine ⟨prop.1.trans full,?_⟩
  intro S sub rank
  have no := prop.2 S sub rank
  change ¬(_<(_ : ℝ) ∨ _<(_ : ℝ)) at no
  exact ⟨(le_of_not_gt (fun high => no (Or.inl high))).trans
      (mul_le_mul_of_nonneg_right cut (pow_nonneg (Nat.cast_nonneg _) _)),
    (le_of_not_gt (fun high => no (Or.inr high))).trans
      (mul_le_mul_of_nonneg_right cut (pow_nonneg (Nat.cast_nonneg _) _))⟩

/-- The actual machine and the actual post-history closure meet the finite
fresh-list supply theorem on every valid state. In particular no trajectory-level
geometric or preservation hypotheses remain. -/
theorem closed_supply {α : ℝ} (hp : 0<α) (cut : z.σ≤overloadTolerance e.sw hp)
    {O : Set (Site n)} {m : Site n→ℕ} {lam : ℕ} (down : ∀ I∈O,∀ S⊆I,S∈O)
    (originalHoles : initialHoles (ordinary n) O (h+1)⊆z.init)
    (originalDefects : Robust.defects O (ordinary n (h+1)) m lam ⊆z.fixed)
    (full : plus (h+1) O m lam⊆e.full)
    (maskCount : ∀ g : Fin q ↪ Fin n,(univ.map g).powersetCard (h+1)⊆e.full →
      α*(n:ℝ)^Fintype.card (Fresh q A)≤(Mask.available e.sw g e.full e.forbidden e.color).card)
    (mp : 0<M) (L : ℕ) (sized : 2≤(n:ℝ)^(q-(h+1))) (np : 0<n) :
    (machine).Supply M L (((n:ℝ)^(q-(h+1)))⁻¹)
      ((α/2)*Real.exp (-2*(q.choose (h+1):ℝ))/(1+(q.choose (h+1):ℝ)*q)^((q.choose (h+1))*(q-(h+1))))
      (fun st _=>z.Valid st) :=
  Machine.supply e z.callback large pos small scale hp maskCount L sized np _
    (fun st _ valid => z.safe e hp cut down originalHoles originalDefects full st valid)
    (fun st u valid _ F _ => z.update_valid large pos small scale st valid mp u L F)

end DesignThresholds.Switch.Machine.ClosingSetup
