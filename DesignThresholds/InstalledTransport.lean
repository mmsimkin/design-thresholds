module

public import DesignThresholds.AbsorberPlacement
public import DesignThresholds.PlacedStates

@[expose] public section

namespace DesignThresholds.Template.TopPlacement
open Signed RefinedAbsorption Finset

/-- Transport the same abstract template through the current eligible
physical records, including after the original reserve loses faces. -/
theorem Installed.transport {q h n b w a : ℕ} (rq : h+1≤q) {X live Y blocks forbidden : Finset (Site n)}
    {good : Site n → Prop} {P row : Site n → Weights (Fin n)}
    {J extra off on : Site n → Finset (Site n)} {B K : ℕ→ℝ} {ε : ℝ}
    (abs : AbstractOrdinary q (h+1) b X Y blocks) (kept : live⊆X)
    (copies : CopySystem q h w live Y forbidden good P J row K ε)
    (inst : Installed q h a (live∪Y) (eligible blocks (powersetCard (h+1)) X live)
      forbidden J good extra off on B ε) :
    let used := eligible blocks (powersetCard (h+1)) X live
    let A := used.biUnion extra ∪ Y.biUnion J
    ∃ tickets, PhysicalOrdinary q (h+1) (2*max 1 b) live A tickets ∧
      (∀ i b t, (i,b,t)∈tickets ↔ i∈used ∧ t∈(if b then on i else off i)) ∧
      (∀ f∈A, f.card=h+1 ∧ f∉forbidden ∧ ∀ C⊆f, C.card≤h → good C) ∧
      (∀ C : Site n, C.card≤h →
        (degree (A∪live) C:ℝ)≤B C.card*ε*(n:ℝ)^(h+1-C.card) ∧
        ((tickets.filter (fun t => C⊆t.2.2)).card:ℝ)≤
          (2*max 1 b:ℕ)*(B C.card*ε*(n:ℝ)^(h+1-C.card))) := by
  classical
  let used := eligible blocks (powersetCard (h+1)) X live
  let A := used.biUnion extra ∪ Y.biUnion J
  obtain ⟨tickets,ok,tokens⟩ := ordinary_from_placed rq abs live kept J extra on off copies.identity
    copies.distinct inst.disjoint inst.avoids (fun i hi => ⟨inst.inactive i hi,
      by simpa only [piece,union_comm] using inst.active i hi⟩)
  have liveEq : live.biUnion J = live := by
    ext f
    constructor
    · intro hf
      obtain ⟨s,hs,mem⟩ := mem_biUnion.mp hf
      rw [copies.identity s hs,mem_singleton] at mem
      exact mem ▸ hs
    · intro hf
      exact mem_biUnion.mpr ⟨f,hf,by simp [copies.identity _ hf]⟩
  have same : A∪live = (live∪Y).biUnion J ∪ used.biUnion extra := by
    rw [union_biUnion,liveEq]
    simp only [A,union_comm,union_assoc]
  refine ⟨tickets,ok,tokens,?_,?_⟩
  · intro f hf
    rcases mem_union.mp hf with e|y
    · obtain ⟨i,hi,fi⟩ := mem_biUnion.mp e
      exact inst.legal i hi f fi
    · obtain ⟨s,hs,fs⟩ := mem_biUnion.mp y
      exact copies.allowed s (mem_union_right _ hs) f fs
  · intro C hc
    have deg : (degree (A∪live) C:ℝ)≤_ := same ▸ inst.degrees C hc
    have bound := Nat.cast_le (α:=ℝ).mpr (ok.lower_load C (by omega))
    rw [Nat.cast_mul,mul_comm] at bound
    exact ⟨deg,bound.trans (mul_le_mul_of_nonneg_left deg (Nat.cast_nonneg _))⟩

end DesignThresholds.Template.TopPlacement
