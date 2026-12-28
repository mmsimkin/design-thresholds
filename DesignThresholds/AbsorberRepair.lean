module

public import DesignThresholds.AbsorberPlacement

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Physical absorber records retained across a change of their copy family. -/
noncomputable section
namespace DesignThresholds.Template.TopPlacement
open Signed Replacement RefinedAbsorption

private abbrev RootRecord {n : ℕ} (q h N b : ℕ) (J : Site n→Finset (Site n)) (t : Site n) :=
  CompactRooted (oldPiece (h+1) J t) (piece (h+1) J t) q (h+1) N b

private def moveRoot {n q h N b : ℕ} {A D : Finset (Site n)} (eq:A=D)
    (root : CompactRooted (A.biUnion id) A q (h+1) N b) : CompactRooted (D.biUnion id) D q (h+1) N b :=
  eq ▸ root

private theorem move_pattern {n q h N b : ℕ} {A D : Finset (Site n)} (eq:A=D)
    (root : CompactRooted (A.biUnion id) A q (h+1) N b) : (moveRoot eq root).pattern=root.pattern := by
  subst D
  rfl

/-- A current physical state keeps its original signed incidence counts and
both of its actual candidate families, for reuse after any batch of changes. -/
structure AbsorberState {n : ℕ} (q h N b : ℕ) (D live forbidden : Finset (Site n))
    (J : Site n→Finset (Site n)) (good : Site n→Prop) (B : ℕ→ℝ) (ε : ℝ) where
  compact : ∀ t∈live, CompactRooted (oldPiece (h+1) J t) (piece (h+1) J t) q (h+1) N b
  assign : Site n→Fin N→Fin n
  weights : Site n→Weights (Fin n)
  fresh : Site n→Site n
  off : Site n→Finset (Site n)
  on : Site n→Finset (Site n)
  placed : Stage (h:=h) (w:=b) (D.biUnion J) live forbidden (oldPiece (h+1) J) (copyRows D J)
    (extraPattern live J compact) good B ε assign weights fresh (h+1)
  installed : Installed q h b D live forbidden J good
    (fun t => packing (extraPattern live J compact t) (assign t)) off on B ε

def AbsorberState.extra {n q h N b : ℕ} {D live forbidden : Finset (Site n)}
    {J : Site n→Finset (Site n)} {good : Site n→Prop} {B : ℕ→ℝ} {ε : ℝ} (s : AbsorberState q h N b D live forbidden J good B ε)
    (t : Site n) := packing (extraPattern live J s.compact t) (s.assign t)

/-- Repair after a batch. At a retained site its abstract face records have
survived, every old additional face is still legal and the new copy pool
avoids it. Only vacant sites require a compact pattern. The actual OFF and
ON candidate lists at retained sites are returned verbatim. -/
theorem repair_absorber_state {n q h w b N faceCap n₀ : ℕ} {X Y forbidden D₀ live₀ forbidden₀ : Finset (Site n)}
    {P row : Site n→Weights (Fin n)} {J J₀ : Site n→Finset (Site n)}
    {good₀ good : Site n→Prop} [DecidablePred good] {copyCap B : ℕ→ℝ} {ε δ δ₀ ε₀ F : ℝ}
    (before : AbsorberState q h N b D₀ live₀ forbidden₀ J₀ good₀ B ε)
    (sys : CopySystem q h w X Y forbidden good P J row copyCap ε)
    (live seed : Finset (Site n)) (was : seed⊆live₀) (kept : seed⊆live)
    (children : ∀ t∈seed, ∀ S∈t.powersetCard (h+1), S∈D₀ ∧ S∈X∪Y ∧ J₀ S=J S)
    (survive : ∀ t∈seed, ∀ f∈before.extra t, f∉(X∪Y).biUnion J ∧ f∉forbidden ∧
      ∀ C⊆f, C.card≤h → good C)
    (newPatterns : ∀ t∈live \ seed, Nonempty (CompactRooted (oldPiece (h+1) J t) (piece (h+1) J t) q (h+1) N b))
    (rankD : X∪Y⊆ordinary n (h+1))
    (size : ∀ t∈live, t.card=q) (supported : ∀ t∈live, t.powersetCard (h+1)⊆X∪Y)
    (loads : ∀ S∈X∪Y, (live.filter (S∈Finset.powersetCard (h+1) ·)).card≤faceCap)
    (hK : 0≤copyCap h) (hF : 0≤F)
    (cal : PlacementCalibration (h+1) (b*2^(h+1)) (((q.choose (h+1)*w)*(h+1))+N) b
      (copyCap h+copyCap h*faceCap*b) F B δ₀ ε₀ n₀)
    (hn : n₀≤n) (hε : 0<ε) (hδ : δ≤δ₀) (small : ε≤ε₀) (scale : 1≤ε*n)
    (missing : ∀ C : Site n, C.card<h → good C →
      ((Finset.univ.filter (fun x => x∉C ∧ ¬good (insert x C))).card:ℝ)≤δ*n)
    (avoid : ∀ C : Site n, C.card=h → good C → (degree forbidden C:ℝ)≤(δ+F*ε)*n) :
    ∃ after : AbsorberState q h N b (X∪Y) live forbidden J good B ε,
      ∀ t∈seed, after.assign t=before.assign t ∧ after.weights t=before.weights t ∧ after.fresh t=before.fresh t ∧
        after.extra t=before.extra t ∧ after.off t=before.off t ∧ after.on t=before.on t := by
  classical
  have roots (t) (ht:t∈seed) : piece (h+1) J₀ t=piece (h+1) J t :=
    Finset.biUnion_congr rfl (fun S hs => (children t ht S hs).2.2)
  let compact (t : Site n) (ht:t∈live) : RootRecord q h N b J t :=
    if hs:t∈seed then moveRoot (roots t hs) (before.compact t (was hs))
    else Classical.choice (newPatterns t (Finset.mem_sdiff.mpr ⟨ht,hs⟩))
  let oldPat := extraPattern live₀ J₀ before.compact
  let pat := extraPattern live J compact
  have same (t) (ht:t∈seed) : pat t=oldPat t := by
    simp only [pat,oldPat,extraPattern,dite_eq_left (kept ht),dite_eq_left (was ht),compact,dite_eq_left ht,move_pattern]
  have old (t) (ht:t∈seed) : oldPiece (h+1) J t=oldPiece (h+1) J₀ t := congrArg (Finset.biUnion · id) (roots t ht).symm
  have pared := before.placed.retain seed was ((X∪Y).biUnion J) forbidden (copyRows (X∪Y) J) good
    (fun t ht S hs => by obtain ⟨s₀,s₁,eq⟩ := children t ht S hs; simp only [copyRows,ite_eq_left s₁,ite_eq_left s₀,eq])
    survive
  have base : Stage (h:=h) (w:=b) ((X∪Y).biUnion J) seed forbidden (oldPiece (h+1) J) (copyRows (X∪Y) J)
      pat good B ε before.assign before.weights before.fresh (h+1) :=
    ⟨fun t ht => by rw [old t ht,same t ht]; exact pared.records t ht,
     fun t ht u hu => by rw [same t ht,same u hu]; exact pared.distinct t ht u hu,pared.budget⟩
  have oldStates (t) (ht:t∈seed) :
      let E := packing (pat t) (before.assign t)
      IsDecomposition q (h+1) E (before.off t) ∧ IsDecomposition q (h+1) (piece (h+1) J t∪E) (before.on t) ∧
        (before.off t).card≤b ∧ (before.on t).card≤b := by
    dsimp only
    rw [same t ht,←roots t ht]
    exact ⟨before.installed.inactive t (was ht),before.installed.active t (was ht),(before.installed.width t (was ht)).2⟩
  obtain ⟨σ,v,W,off,on,stage,installed,stable⟩ := refill_absorbers sys live seed kept rankD size supported loads compact hK hF
    cal hn hε hδ small scale missing avoid before.assign before.weights before.fresh base before.off before.on oldStates
  refine ⟨⟨compact,σ,v,W,off,on,stage,installed⟩,?_⟩
  intro t ht
  obtain ⟨s,w,f,a,b⟩ := stable t ht
  refine ⟨s,w,f,?_,a,b⟩
  change packing (pat t) (σ t)=packing (oldPat t) (before.assign t)
  rw [same t ht,s]


/-- Initial records in the form consumed by every later repair. -/
theorem initialize_absorber_state {n q h w b N faceCap n₀ : ℕ} {X Y forbidden : Finset (Site n)}
    {P row : Site n→Weights (Fin n)} {J : Site n→Finset (Site n)} {good : Site n→Prop} [DecidablePred good]
    {copyCap B : ℕ→ℝ} {ε δ δ₀ ε₀ F : ℝ} (sys : CopySystem q h w X Y forbidden good P J row copyCap ε)
    (live : Finset (Site n)) (rankD : X∪Y⊆ordinary n (h+1))
    (size : ∀ t∈live, t.card=q) (supported : ∀ t∈live, t.powersetCard (h+1)⊆X∪Y)
    (loads : ∀ S∈X∪Y, (live.filter (S∈Finset.powersetCard (h+1) ·)).card≤faceCap)
    (patterns : ∀ t∈live, Nonempty (CompactRooted (oldPiece (h+1) J t) (piece (h+1) J t) q (h+1) N b))
    (hK : 0≤copyCap h) (hF : 0≤F)
    (cal : PlacementCalibration (h+1) (b*2^(h+1)) (((q.choose (h+1)*w)*(h+1))+N) b
      (copyCap h+copyCap h*faceCap*b) F B δ₀ ε₀ n₀)
    (hn : n₀≤n) (hε : 0<ε) (hδ : δ≤δ₀) (small : ε≤ε₀) (scale : 1≤ε*n)
    (missing : ∀ C : Site n, C.card<h → good C →
      ((Finset.univ.filter (fun x => x∉C ∧ ¬good (insert x C))).card:ℝ)≤δ*n)
    (avoid : ∀ C : Site n, C.card=h → good C → (degree forbidden C:ℝ)≤(δ+F*ε)*n) :
    Nonempty (AbsorberState q h N b (X∪Y) live forbidden J good B ε) := by
  classical
  let compact := fun (t : Site n) (ht : t∈live) => Classical.choice (patterns t ht)
  let σ₀ : Site n→Fin N→Fin n := fun _ _ => ⟨0,(cal.large n hn).1⟩
  have base : Stage (h:=h) (w:=b) ((X∪Y).biUnion J) ∅ forbidden (oldPiece (h+1) J) (copyRows (X∪Y) J)
      (extraPattern live J compact) good B ε σ₀ (fun _ _ => 0) (fun _ => ∅) (h+1) := by
    refine ⟨by simp,by simp,?_⟩
    intro T _
    simp only [variableDegree,Finset.sum_empty,Nat.cast_zero]
    have pos := cal.positive T.card
    positivity
  obtain ⟨σ,v,W,off,on,stage,states,_⟩ := refill_absorbers sys live ∅ (Finset.empty_subset _) rankD size supported loads
    compact hK hF cal hn hε hδ small scale missing avoid σ₀ _ _ base (fun _ => ∅) (fun _ => ∅) (by simp)
  exact ⟨⟨compact,σ,v,W,off,on,stage,states⟩⟩

end DesignThresholds.Template.TopPlacement
