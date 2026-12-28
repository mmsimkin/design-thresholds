module

public import DesignThresholds.HierarchyRepair
public import DesignThresholds.CopyRepair
public import DesignThresholds.BatchDiscard
public import DesignThresholds.InstalledTransport

@[expose] public section

/-! A single calibration and complete saved state for ordinary template repairs. -/
noncomputable section
namespace DesignThresholds.Template.TopPlacement
open Signed Replacement Filter
open scoped Classical

structure DynamicPlan (q h b : ℕ) where
  mass : ℕ
  lowerCap : ℝ
  lowerPos : 0<lowerCap
  lowerδ : ℝ
  lowerN : ℕ
  hierarchy : HierarchyService h mass lowerCap lowerδ lowerN
  w : ℕ
  oldCap : ℕ
  copyN : ℕ
  one : 1≤w
  copyCap : ℕ→ℝ
  copyPos : ∀ j, 0<copyCap j
  a : ℕ
  extraN : ℕ
  cap : ℕ→ℝ
  capPos : ∀ j, 0<cap j
  copyδ : ℝ
  copyε : ℝ
  copyStart : ℕ
  copyCal : PlacementCalibration (h+1) (w*2^(h+1)) (oldCap+copyN) w (1+lowerCap*b*w) (cap h) copyCap copyδ copyε copyStart
  extraδ : ℝ
  extraε : ℝ
  extraStart : ℕ
  extraCal : PlacementCalibration (h+1) (a*2^(h+1)) ((q.choose (h+1)*w)*(h+1)+extraN) a
    (copyCap h+copyCap h*b*a) 0 cap extraδ extraε extraStart
  recipes : ∀ n≥copyStart, ∀ (good : Site n→Prop) (P : LowerRows n) (W : LowerLabels n),
    PhysicalHierarchy n h mass lowerCap good P W → ∀ S : Site n, S.card=h+1 → ∃ c : CopyRecipe n copyN, c.Valid q h w oldCap S P
  patterns : ∀ {n : ℕ} {X Y forbidden : Finset (Site n)} {good : Site n→Prop} {P row : LowerRows n}
      {J : Site n→Finset (Site n)} {ε : ℝ},
    CopySystem q h w X Y forbidden good P J row copyCap ε → ∀ t : Site n, t.card=q → t.powersetCard (h+1)⊆X∪Y →
      Nonempty (CompactRooted (oldPiece (h+1) J t) (piece (h+1) J t) q (h+1) extraN a)
  tolerance : ℝ
  positive : 0<tolerance
  δle : tolerance≤lowerδ ∧ tolerance≤copyδ ∧ tolerance≤extraδ
  εle : tolerance≤copyε ∧ tolerance≤extraε

def DynamicPlan.order {q h b : ℕ} (p : DynamicPlan q h b) := max p.lowerN (max p.copyStart p.extraStart)

theorem dynamic_plan (q h b : ℕ) (rq : h+1<q) : Nonempty (DynamicPlan q h b) := by
  obtain ⟨M,_,K,hK,δL,dL,nL,⟨service⟩⟩ := hierarchy_service h
  obtain ⟨w,o,N,nC,one,B,hB,δC,dC,recipes,cals⟩ := copy_repair_calibration q h M rq.le K b 1 hK.le (Nat.cast_nonneg _) zero_le_one
  obtain ⟨a,T,patterns⟩ := copy_absorber_patterns q h w rq
  have hb := (hB h).le
  obtain ⟨G,δA,dA,εA,eA,nA,absCal⟩ := choose_placement_constants (h+1) (a*2^(h+1)) ((q.choose (h+1)*w)*(h+1)+T) a
    (B h+B h*b*a) 0 (by positivity) (le_refl _)
  obtain ⟨εC,eC,copyCal⟩ := cals (G h) (absCal.positive h).le
  let δ₀ := min (min δL δC) (min δA (min εC εA))
  refine ⟨⟨M,K,hK,δL,nL,service,w,o,N,one,B,hB,a,T,G,absCal.positive,δC,εC,nC,copyCal,
    δA,εA,nA,absCal,recipes,fun sys t => patterns sys (le_refl _) t,δ₀,lt_min (lt_min dL dC) (lt_min dA (lt_min eC eA)),?_,?_⟩⟩
  · exact ⟨(min_le_left ..).trans (min_le_left ..),(min_le_left ..).trans (min_le_right ..),(min_le_right ..).trans (min_le_left ..)⟩
  · exact ⟨(min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)),(min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))⟩

def CopyState.drop_extra {n q h w oldCap N : ℕ} {X Y forbidden retained : Finset (Site n)} {good : Site n→Prop}
    {P : LowerRows n} {B : ℕ→ℝ} {ε : ℝ} (s : CopyState q h w oldCap N X Y (forbidden∪retained) good P B ε) :
    CopyState q h w oldCap N X Y forbidden good P B ε where
  recipes := s.recipes
  assign := s.assign
  weights := s.weights
  fresh := s.fresh
  signed := s.signed
  valid := s.valid
  placed := s.placed.retain Y (Finset.Subset.refl _) X forbidden P good (fun _ _ _ _ => rfl) (fun S hs f hf => by
    have face := (s.placed.records S hs).faces f hf
    exact ⟨face.2.1,fun hb => face.2.2.1 (Finset.mem_union_left _ hb),face.2.2.2.2⟩)
  system := s.system.restrict_forbidden

def survivedX {n : ℕ} (X drops retired : Finset (Site n)) :=
  X.filter (fun f => (∀ C∈drops, ¬C⊆f) ∧ f∉retired)

structure DynamicState {n q h b : ℕ} (p : DynamicPlan q h b) (original Y blocks X forbidden : Finset (Site n))
    (good : Site n→Prop) (ε : ℝ) where
  abstract : AbstractOrdinary q (h+1) b original Y blocks
  subset : X⊆original
  ridgeX : ∀ C : Site n, C.card=h → (degree original C:ℝ)≤ε*n
  ridgeY : ∀ C : Site n, C.card=h → (degree Y C:ℝ)≤b*ε*n
  ridgeBlocks : ∀ C : Site n, C.card=h → (degree blocks C:ℝ)≤((b:ℝ)+1)*b*ε*n
  empty : good ∅
  downward : ∀ S, good S → ∀ C⊆S, good C
  P : LowerRows n
  W : LowerLabels n
  saved : p.hierarchy.saved good P W
  copies : CopyState q h p.w p.oldCap p.copyN X Y forbidden good P p.copyCap ε
  absorbers : AbsorberState q h p.extraN p.a (X∪Y) (eligible blocks (Finset.powersetCard (h+1)) original X)
    forbidden copies.copy good p.cap ε

namespace DynamicState
variable {n q h b : ℕ} {p : DynamicPlan q h b} {original Y blocks X forbidden : Finset (Site n)} {good : Site n→Prop} {ε : ℝ}
variable (s : DynamicState p original Y blocks X forbidden good ε)
def allFaces (t : Site n) := piece (h+1) s.copies.copy t ∪ s.absorbers.extra t

def survivors (drops retired : Finset (Site n)) :=
  let used := eligible blocks (Finset.powersetCard (h+1)) original X
  used \ batchHits s.P h used s.allFaces drops retired

/-- Current physical tickets indexed by abstract candidate, state, and block. -/
def tickets : Finset (Ticket n) :=
  (eligible blocks (Finset.powersetCard (h+1)) original X).biUnion fun t =>
    Finset.univ.biUnion fun bit : Bool => ((if bit then s.absorbers.on t else s.absorbers.off t)).image (fun Q => (t,bit,Q))

theorem ticket_mem (t : Site n) (bit : Bool) (Q : Site n) :
    (t,bit,Q)∈s.tickets ↔ t∈eligible blocks (Finset.powersetCard (h+1)) original X ∧ Q∈(if bit then s.absorbers.on t else s.absorbers.off t) := by
  cases bit <;> simp [tickets,and_comm,and_left_comm]

theorem served (rq:h+1≤q) :
    let used := eligible blocks (Finset.powersetCard (h+1)) original X
    let A := used.biUnion s.absorbers.extra ∪ Y.biUnion s.copies.copy
    ∃ tickets, PhysicalOrdinary q (h+1) (2*max 1 b) X A tickets ∧
      (∀ t bit Q, (t,bit,Q)∈tickets ↔ t∈used ∧ Q∈(if bit then s.absorbers.on t else s.absorbers.off t)) ∧
      (∀ f∈A, f.card=h+1 ∧ f∉forbidden ∧ ∀ C⊆f, C.card≤h → good C) ∧
      ∀ C : Site n, C.card≤h → (degree (A∪X) C:ℝ)≤p.cap C.card*ε*(n:ℝ)^(h+1-C.card) ∧
        ((tickets.filter (fun t => C⊆t.2.2)).card:ℝ)≤(2*max 1 b:ℕ)*(p.cap C.card*ε*(n:ℝ)^(h+1-C.card)) :=
  s.absorbers.installed.transport rq s.abstract s.subset s.copies.system

/-- The physical transport theorem for the canonical saved ticket set. -/
theorem current (rq:h+1≤q) :
    let used := eligible blocks (Finset.powersetCard (h+1)) original X
    let A := used.biUnion s.absorbers.extra ∪ Y.biUnion s.copies.copy
    PhysicalOrdinary q (h+1) (2*max 1 b) X A s.tickets ∧
      (∀ f∈A, f.card=h+1 ∧ f∉forbidden ∧ ∀ C⊆f, C.card≤h → good C) ∧
      ∀ C : Site n, C.card≤h → (degree (A∪X) C:ℝ)≤p.cap C.card*ε*(n:ℝ)^(h+1-C.card) ∧
        ((s.tickets.filter (fun t => C⊆t.2.2)).card:ℝ)≤(2*max 1 b:ℕ)*(p.cap C.card*ε*(n:ℝ)^(h+1-C.card)) := by
  obtain ⟨tk,state,mem,ok,load⟩ := s.served rq
  have eq : tk=s.tickets := by
    ext ⟨t,bit,Q⟩
    exact (mem t bit Q).trans (s.ticket_mem t bit Q).symm
  exact eq ▸ ⟨state,ok,load⟩


end DynamicState

end DesignThresholds.Template.TopPlacement
