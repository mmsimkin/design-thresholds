module

public import DesignThresholds.PartiteLowerService

@[expose] public section

/-! Place the variables of the top signed filling while the retained loads
remain frozen. Every lower subset meeting a new variable passes saturation.
Those checks still apply to the second placement of private copy vertices. -/
noncomputable section
namespace DesignThresholds.PartiteLift
open Finset Replacement
open scoped Classical
variable {q n h : ℕ}

theorem place_top_named {P E : Type*} [Fintype P] [DecidableEq P] [DecidableEq E]
    (F : Finset (NamedSet P (Fin q×Fin n))) (O : Physical q n) (part : P→Fin q)
    (G : Set (Physical q n)) (face : E→Physical q n) (W : Finset E) (forbidden : Finset (Physical q n))
    {Q labels width n₀ : ℕ} {L : ℕ→ℝ} {C a ε δ δ₀ ε₀ : ℝ}
    (cal : PlacementCalibration (h+1) Q labels width C a L δ₀ ε₀ n₀)
    (rq : h+1<q) (hn : n₀≤n) (ep : 0<ε) (small : ε≤ε₀) (dp : δ≤δ₀) (ap : 0≤a)
    (space : O.card+Fintype.card P≤labels) (count : F.card*2^(h+1)≤Q) (host : LowerHost q (h+1) n δ G)
    (ban : ∀T∈G,T.card=h → (degree forbidden T:ℝ)≤(δ+a*ε)*n)
    (sizes : ∀e∈W,(face e).card=h+1) (load : ∀ T : Physical q n,T.card≤h →
      ((through face W T).card:ℝ)≤L T.card*ε*(n:ℝ)^(h+1-T.card))
    (owned : ∀b∈F,b.1⊆O) (legal : ∀b∈F,arity b=h+1 ∧ b.2.Nonempty ∧ ∀T⊆b.1,T∈G)
    (compat : Replacement.Compatible univ (fun i=>labelClass n (part i)) F) :
    ∃σ : P→Fin q×Fin n,(∀i,(σ i).1=part i) ∧ Function.Injective σ ∧ (∀i,σ i∉O) ∧ Set.InjOn (realize σ) F ∧
      ∀b∈F, ∀T⊆realize σ b,
        (T.card≤h → T∈G ∧ (¬T⊆b.1 → ((through face W T).card:ℝ)<L T.card*ε*(n:ℝ)^(h+1-T.card)/2)) ∧
        (h<T.card → T∉forbidden ∧ T∉W.image face) := by
  obtain ⟨σ,parts,ok⟩ := place_bounded F O univ (fun i=>labelClass n (part i)) face W forbidden (·∈G) cal
    le_rfl (Nat.le_succ _) hn ep dp ap space count (fun _=>card_labelClass ..) (fun _=>subset_univ _)
    sizes (fun T _=>load T) (fun i T _ sz live dis=> PartiteAbsorber.missing_bound (by omega) (cal.large n hn).1 G host.legal host.missing
      (part i) T (by omega) live dis) (fun _=>⟨rfl,small,fun T _ sz live=>ban T live sz⟩) (subset_univ _) owned
    (fun t ht=>(legal t ht).1) (fun t ht=>by have sz := (legal t ht).1;have := card_pos.mpr (legal t ht).2.1;unfold arity at sz;omega)
    (fun t ht=>(legal t ht).2.2) compat
  exact ⟨σ,fun i=>mem_labelClass.mp (parts i),ok⟩

theorem top_terms {E : Type*} [DecidableEq E] {M : ℕ} (P : RecordMap q n) (G : Set (Physical q n))
    (low : Prior h M P G) (S : Physical q n) (sz : S∈partite q n (h+1))
    (face : E→Physical q n) (W : Finset E) (forbidden : Finset (Physical q n))
    {Q labels width n₀ : ℕ} {L : ℕ→ℝ} {C a ε δ δ₀ ε₀ : ℝ}
    (cal : PlacementCalibration (h+1) Q labels width C a L δ₀ ε₀ n₀)
    (rq : h+1<q) (hn : n₀≤n) (ep : 0<ε) (small : ε≤ε₀) (dp : δ≤δ₀) (ap : 0≤a)
    (room : (2^(h+1)*M)*(h+1)+q≤labels) (count : (2^(h+1)*M)*2^(h+1)≤Q)
    (host : LowerHost q (h+1) n δ G) (ban : ∀T∈G,T.card=h → (degree forbidden T:ℝ)≤(δ+a*ε)*n)
    (sizes : ∀e∈W,(face e).card=h+1) (load : ∀T : Physical q n,T.card≤h →
      ((through face W T).card:ℝ)≤L T.card*ε*(n:ℝ)^(h+1-T.card)) :
    let A := S.image Prod.fst
    let B := inputs P S
    let O := previousLabels A B
    ∃z : Fin q→Fin n,(∀i,(i,z i)∉O) ∧
      (∀I⊆A,I≠A → marginal I (lift A z B)=B I) ∧ mass (lift A z B)≤((2^(h+1)*M:ℕ):ℤ) ∧
      ∀t∈(lift A z B).support,Typed A t ∧ Robust.GoodFace G t ∧
        (∃i∈A,(i,z i)∈t ∧ ∃u∈(B (A.erase i)).support,t∩O⊆u) ∧
        ∀T⊆t,T.card≤h → ¬T⊆O → ((through face W T).card:ℝ)<L T.card*ε*(n:ℝ)^(h+1-T.card)/2 := by
  intro A B O
  have kA : A.card=h+1 := (mem_partite.mp sz).2
  obtain ⟨ok,typed,cap,live⟩ := low.at_site S sz
  let F := successorPattern A B
  have owns (b) (hb:b∈F) : b.1⊆O := subset_biUnion_of_mem Prod.fst hb
  have row (b) (hb:b∈F) := successorPattern_row A B ok typed hb
  have compat : Replacement.Compatible univ (fun i=>labelClass n i) F := compatible_parts _ _
    (fun t ht=>(row t ht).2.2.1) (fun _ _=>Function.injective_id.injOn)
  obtain ⟨σ,parts,_,off,_,pass⟩ := place_top_named F O id G face W forbidden cal rq hn ep small dp ap
    (by rw [Fintype.card_fin];apply le_trans _ room;apply Nat.add_le_add_right;simpa only [kA] using previousLabels_bound A B M ok typed cap)
    ((Nat.mul_le_mul_right _ (by simpa only [kA] using successorPattern_bound A B M cap)).trans count)
    host ban sizes load owns (fun t ht=>by
      obtain ⟨ar,fresh,_,i,hi,u,hu,inc⟩ := row t ht
      exact ⟨ar.trans kA,fresh,fun v sub=>live _ (erase_subset ..) (fun eq=>notMem_erase i A (eq.symm ▸ hi)) u hu v (sub.trans inc)⟩) compat
  let z (i : Fin q) := (σ i).2
  have sigma : (fun i=>(i,z i))=σ := funext (fun i=>Prod.ext (parts i).symm rfl)
  have safe : ∀i,(i,z i)∉O := by simpa only [←sigma] using off
  refine ⟨z,safe,(fun I sub ne=>lift_marginal z ok sub ne),(by simpa only [kA,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using lift_mass A z B M cap),?_⟩
  intro t ht
  obtain ⟨b,hb,eq⟩ := successorPattern_realizes A B typed z ht
  have sz := (typed_card (typed_lift typed ht)).trans kA
  rw [sigma] at eq
  have all := pass b hb
  rw [eq] at all
  exact ⟨typed_lift typed ht,(fun T sub=>((all T sub.subset).1 (by have := card_lt_card sub;omega)).1),
    lift_old_support ok O (fun i _=>safe i) ht,
    (fun T sub small bad=>((all T sub).1 small).2 (fun inside=>bad (inside.trans (owns b hb))))⟩

end DesignThresholds.PartiteLift
