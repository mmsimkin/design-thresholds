module

public import DesignThresholds.DamageCoordinates
public import DesignThresholds.DeletedExtensions

@[expose] public section

/-! Historical witnesses for the reserve damage rule in §7, before each ridge deletion. -/
noncomputable section
namespace DesignThresholds.Damage
open Pattern Cascade

variable {P V : Type*} [Fintype P] [DecidableEq P] [Fintype V] [DecidableEq V]

/-- Words with one specified ordering of the root and every required face sampled in H. -/
def initialWords (A : Finset (P → V)) (pattern : Finset (Finset P)) (base : Finset P)
    (labels : P → V) (H : Finset (Finset V)) :=
  (sampledWords A pattern H).filter fun w => ∀ i ∈ base, w i = labels i

/-- The actual reserve left after deleting supersets of lower records, retired faces,
and original demand defects. H is the initial physical reserve sample. -/
def survivingReserve (H records retired defects : Finset (Finset V)) : Finset (Finset V) := by
  classical
  exact H.filter fun f => Survives records f ∧ f ∉ retired ∧ f ∉ defects

/-- A historically sampled assignment has a required face containing a recorded lower set. -/
def hasRecord (pattern : Finset (Finset P)) (records : Finset (Finset V)) (w : P → V) : Prop :=
  ∃ T ∈ pattern, ∃ B ∈ records, B ⊆ T.image w

def recordedWords (original : Finset (P → V)) (pattern : Finset (Finset P))
    (records : Finset (Finset V)) : Finset (P → V) := by
  classical
  exact original.filter (hasRecord pattern records)

private theorem blocked_face_count (A : Finset (P → V)) (base T : Finset P) (labels : P → V)
    (records forbidden : Finset (Finset V)) (x : P) (hx : x ∈ T) (hxb : x ∉ base)
    {k : ℕ} (shape : T.card = k+1) (bound : ℝ) (hb : 0 ≤ bound)
    (inj : ∀ w ∈ A, Function.Injective w) (fixes : ∀ w ∈ A, ∀ i ∈ base, w i = labels i)
    (blocked : ∀ w ∈ A, T.image w ∈ forbidden ∧ Survives records (T.image w))
    (load : ∀ R, R.card = k → Survives records R →
      ((forbidden.filter (R ⊆ ·)).card : ℝ) ≤ bound) :
    (A.card:ℝ) ≤ (Fintype.card V:ℝ)^((Finset.univ \ base).card-1)*bound := by
  classical
  let rem := (Finset.univ \ base).erase x
  let key (w : P → V) (j : rem) := w j
  let extend (g : rem → V) (i : P) := if hi : i ∈ rem then g ⟨i,hi⟩ else labels i
  let part (g : rem → V) := (T.erase x).image (extend g)
  have remCard : rem.card = (Finset.univ \ base).card-1 :=
    Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hxb⟩)
  have reconstruct (w : P → V) (hw : w ∈ A) {i : P} (hi : i ≠ x) : extend (key w) i = w i := by
    by_cases h : i ∈ base
    · have notRem : i ∉ rem := fun hh => (Finset.mem_sdiff.mp (Finset.mem_erase.mp hh).2).2 h
      simp [extend,notRem,fixes w hw i h]
    · have isRem : i ∈ rem := Finset.mem_erase.mpr ⟨hi,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩⟩
      simp [extend,key,isRem]
  have strip (w : P → V) (hw : w ∈ A) : part (key w) = (T.erase x).image w :=
    Finset.image_congr fun i hi => reconstruct w hw (Finset.mem_erase.mp hi).1
  have face (w : P → V) (hw : w ∈ A) : insert (w x) (part (key w)) = T.image w := by
    rw [strip w hw,← Finset.image_insert,Finset.insert_erase hx]
  have count := two_test_count A ({()} : Finset Unit) (Finset.univ : Finset (rem → V)) forbidden
    (fun _ => ()) key (fun w => w x) (fun _ => part) hb (by
      intro w hw v hv eq
      have keyEq : key w = key v := congrArg (fun z => z.2.1) eq
      have lastEq : w x = v x := congrArg (fun z => z.2.2) eq
      funext i
      by_cases eqi : i = x
      · simpa [eqi] using lastEq
      · rw [← reconstruct w hw eqi, ← reconstruct v hv eqi,keyEq])
    (fun _ _ => by simp) (by
      intro w hw h
      change w x ∈ part (key w) at h
      rw [strip w hw] at h
      obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp h
      exact (Finset.mem_erase.mp hy).1 (inj w hw eq))
    (fun w hw => face w hw ▸ (blocked w hw).1) (by
      intro w hw
      change ((forbidden.filter (part (key w) ⊆ ·)).card:ℝ) ≤ bound
      rw [strip w hw]
      apply load
      · rw [Finset.card_image_of_injective _ (inj w hw),Finset.card_erase_of_mem hx,shape,Nat.add_sub_cancel]
      · intro R hR sub
        exact (blocked w hw).2 R hR (sub.trans (Finset.image_subset_image (Finset.erase_subset _ _))))
  simpa [Fintype.card_fun,remCard] using count

/-- Per tested damaged root, charge retired faces and demand defects only at
ridges that still survived at that time. Any other lost word has a lower record. -/
theorem many_recorded_losses (A : Finset (P → V)) (pattern : Finset (Finset P)) (base : Finset P)
    (labels : P → V) (H records retired defects : Finset (Finset V)) {k : ℕ}
    (inj : ∀ w ∈ A, Function.Injective w)
    (shape : ∀ T ∈ pattern, T.card = k+1 ∧ ∃ x ∈ T, x ∉ base)
    {scale χ ζ : ℝ} (hχ : 0 ≤ χ) (hζ : 0 ≤ ζ)
    (retireDegree : ∀ R, R.card = k → Survives records R → ((retired.filter (R ⊆ ·)).card:ℝ) ≤ χ)
    (defectDegree : ∀ R, R.card = k → Survives records R → ((defects.filter (R ⊆ ·)).card:ℝ) ≤ ζ)
    (initial : 5/6*scale ≤ ((initialWords A pattern base labels H).card:ℝ))
    (damaged : ((initialWords A pattern base labels (survivingReserve H records retired defects)).card:ℝ) ≤ scale/2)
    (small : pattern.card*(Fintype.card V:ℝ)^((Finset.univ \ base).card-1)*(χ+ζ) ≤ scale/12) :
    let original := initialWords A pattern base labels H
    scale/4 ≤ ((recordedWords original pattern records).card:ℝ) := by
  classical
  intro original
  let current := initialWords A pattern base labels (survivingReserve H records retired defects)
  let written := original.filter (hasRecord pattern records)
  let blocked (T : Finset P) := original.filter fun w =>
    T.image w ∈ retired ∪ defects ∧ Survives records (T.image w)
  have hsub : original ⊆ (current ∪ written) ∪ pattern.biUnion blocked := by
    intro w hw
    by_cases record : hasRecord pattern records w
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw,record⟩))
    by_cases lost : ∃ T ∈ pattern, T.image w ∈ retired ∪ defects
    · obtain ⟨T,hT,fail⟩ := lost
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨T,hT,Finset.mem_filter.mpr
        ⟨hw,fail,fun B hB sub => record ⟨T,hT,B,hB,sub⟩⟩⟩)
    obtain ⟨sampled,baseMatch⟩ := Finset.mem_filter.mp hw
    obtain ⟨inA,inH⟩ := Finset.mem_filter.mp sampled
    apply Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨?_,baseMatch⟩))
    refine Finset.mem_filter.mpr ⟨inA,?_⟩
    intro f hf
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hf
    exact Finset.mem_filter.mpr ⟨inH (Finset.mem_image_of_mem _ hT),
      fun B hB sub => record ⟨T,hT,B,hB,sub⟩,
      fun bad => lost ⟨T,hT,Finset.mem_union_left _ bad⟩, fun bad => lost ⟨T,hT,Finset.mem_union_right _ bad⟩⟩
  have per (T : Finset P) (hT : T ∈ pattern) :
      ((blocked T).card:ℝ) ≤ (Fintype.card V:ℝ)^((Finset.univ \ base).card-1)*(χ+ζ) := by
    obtain ⟨rank,x,hx,hxb⟩ := shape T hT
    apply blocked_face_count (blocked T) base T labels records (retired ∪ defects) x hx hxb rank _ (add_nonneg hχ hζ)
    · intro w hw
      exact inj w (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1).1
    · intro w hw
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
    · exact fun _ hw => (Finset.mem_filter.mp hw).2
    · intro R hr live
      rw [Finset.filter_union]
      exact (Nat.cast_le.mpr (Finset.card_union_le ..)).trans (by
        push_cast
        exact add_le_add (retireDegree R hr live) (defectDegree R hr live))
  have inc := (Finset.card_le_card hsub).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add (Finset.card_union_le ..) (Finset.card_biUnion_le ..)))
  have cast : (original.card:ℝ) ≤ current.card+written.card+∑ T ∈ pattern, ((blocked T).card:ℝ) := by exact_mod_cast inc
  have total := Finset.sum_le_sum per
  simp only [Finset.sum_const,nsmul_eq_mul] at total
  change 5/6*scale ≤ (original.card:ℝ) at initial
  change (current.card:ℝ) ≤ scale/2 at damaged
  change _ ≤ (written.card:ℝ)
  linarith only [cast,initial,damaged,total,small]


/-- All boundedly many pairs of positional tests, with one distinguished hole
coordinate outside the ridge. Empty at rank one. -/
def historyPositions (P : Type*) [Fintype P] [DecidableEq P] (k : ℕ) :
    Finset ((Finset P × Finset P) × P) :=
  Finset.univ.filter fun t => t.1.1.card = k ∧ t.1.2.card ≤ k ∧ t.2 ∈ t.1.2 ∧ t.2 ∉ t.1.1

/-- Finite-prefix damage inequality. Time i is the state immediately before the
tested ridge is deleted. Its good-ridge retirement bound is used at that time;
only lower records are transferred to the terminal lists. Each physical root e
is ordered once by labels e. Repeated ridges do not multiply the final charge. -/
theorem damage_history (A : Finset (P → V)) (pattern : Finset (Finset P)) (base : Finset P)
    (labels : Finset V → P → V) (H defects : Finset (Finset V))
    (ridges : List (Finset V)) (badAt : Fin ridges.length → Finset (Finset V))
    (records retired : ℕ → Finset (Finset V)) {k u : ℕ} {p n κ η ambient error χ ζ : ℝ}
    (hp : 0 ≤ p) (hn : 0 ≤ n) (hκ : 0 ≤ κ) (hχ : 0 ≤ χ) (hζ : 0 ≤ ζ)
    (hV : (Fintype.card V:ℝ) ≤ ambient*n) (hP : Fintype.card P = k+u+1)
    (injective : ∀ w ∈ A, Function.Injective w)
    (shape : ∀ T ∈ pattern, T.card = k+1 ∧ ∃ x ∈ T, x ∉ base)
    (good : ¬ ∃ S : Finset P, S.card < k+1 ∧ ∃ T : Finset P, T.card < k+1 ∧
      twoTestFailure A pattern S T p error H)
    (persist : Monotone records) (lower : ∀ B ∈ records ridges.length, B.card ≤ k)
    (rank : ∀ R ∈ ridges, R.card = k) (live : ∀ i, Survives (records i.val) (ridges.get i))
    (throughRidge : ∀ i, ∀ e ∈ badAt i, ridges.get i ⊆ e ∧ base.image (labels e) = e)
    (many : ∀ i, η*n ≤ ((badAt i).card:ℝ))
    (startCount : ∀ i, ∀ e ∈ badAt i, 5/6*(p^pattern.card*n^u) ≤
      ((initialWords A pattern base (labels e) H).card:ℝ))
    (damageTest : ∀ i, ∀ e ∈ badAt i, ((initialWords A pattern base (labels e)
      (survivingReserve H (records i.val) (retired i.val) defects)).card:ℝ) ≤ p^pattern.card*n^u/2)
    (retireDegree : ∀ i : Fin ridges.length, ∀ R, R.card = k → Survives (records i.val) R →
      (((retired i.val).filter (R ⊆ ·)).card:ℝ) ≤ χ*n)
    (defectDegree : ∀ i : Fin ridges.length, ∀ R, R.card = k → Survives (records i.val) R →
      ((defects.filter (R ⊆ ·)).card:ℝ) ≤ ζ*n)
    (small : pattern.card*(Fintype.card V:ℝ)^((Finset.univ \ base).card-1)*(χ*n+ζ*n) ≤ p^pattern.card*n^u/12)
    (finalLoad : ∀ B : Finset V, (((records ridges.length).filter (fun C => C.card = B.card+1 ∧ B ⊆ C)).card:ℝ) ≤ 2*κ*n) :
    let b := (historyPositions P k).card
    (η/4-2*κ*b*(k:ℝ)^k*ambient^u)*p^pattern.card*n^(u+1)*ridges.toFinset.card ≤ b*error := by
  classical
  let original (e : Finset V) := initialWords A pattern base (labels e) H
  let words (i : Fin ridges.length) (e : Finset V) := recordedWords (original e) pattern (records i.val)
  let times (R : Finset V) := Finset.univ.filter fun i => ridges.get i = R
  let bad (R : Finset V) := (times R).biUnion badAt
  let pairs := Finset.univ.biUnion fun i : Fin ridges.length =>
    (badAt i).biUnion fun e => (words i e).image (fun w => (ridges.get i,w))
  let holes (t : (Finset P × Finset P) × P) := (records ridges.length).filter (fun B => B.card = t.1.2.card)
  have rootEq (i : Fin ridges.length) (e : Finset V) (he : e ∈ badAt i) (w : P → V) (hw : w ∈ words i e) :
      base.image w = e :=
    (Finset.image_congr (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2).trans (throughRidge i e he).2
  apply finite_damage_named A pattern H good ridges.toFinset bad pairs (base.image ·) (historyPositions P k)
    (fun t => t.1.1) (fun t => t.1.2) Prod.snd holes hp hn hκ hV
    (fun R hR => rank R (List.mem_toFinset.mp hR)) hP (fun _ ht => (Finset.mem_filter.mp ht).2) injective
  · intro R hR
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hR)
    exact (many i).trans (Nat.cast_le.mpr (Finset.card_le_card (Finset.subset_biUnion_of_mem badAt
      (show i ∈ times (ridges.get i) from Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩))))
  · intro R _ e he
    obtain ⟨i,hi,inBad⟩ := Finset.mem_biUnion.mp he
    have atR := (Finset.mem_filter.mp hi).2
    have count := many_recorded_losses A pattern base (labels e) H (records i.val) (retired i.val) defects
      injective shape (mul_nonneg hχ hn) (mul_nonneg hζ hn) (retireDegree i) (defectDegree i)
      (startCount i e inBad) (damageTest i e inBad) small
    apply count.trans (Nat.cast_le.mpr (Finset.card_le_card_of_injOn (s := words i e) (fun w => (ridges.get i,w)) ?_
      (fun _ _ _ _ eq => congrArg Prod.snd eq)))
    intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr
      ⟨e,inBad,Finset.mem_image_of_mem _ hw⟩⟩, atR, rootEq i e inBad w hw⟩
  · rintro ⟨R,w⟩ hx
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨e,he,hw⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hw
    change (ridges.get i,v) = (R,w) at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨orig,rec⟩ := Finset.mem_filter.mp hv
    obtain ⟨inA,inH⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp orig).1
    obtain ⟨T,hT,B,hB,BT⟩ := rec
    have root := rootEq i e he v hv
    obtain ⟨S,sbase,sEq⟩ := Finset.subset_image_iff.mp (root.symm ▸ (throughRidge i e he).1)
    obtain ⟨W,wT,wEq⟩ := Finset.subset_image_iff.mp BT
    have hBf := persist i.isLt.le hB
    have hS : S.card = k := by
      rw [← Finset.card_image_of_injective _ (injective v inA),sEq]
      exact rank _ (List.get_mem ridges i)
    have hW : W.card ≤ k := by
      rw [← Finset.card_image_of_injective _ (injective v inA),wEq]
      exact lower B hBf
    have outside : ¬ W ⊆ S := fun inc => live i B hB (wEq ▸ sEq ▸ Finset.image_subset_image inc)
    obtain ⟨a,ha,hs⟩ := Finset.not_subset.mp outside
    refine ⟨inA,inH,((S,W),a),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hS,hW,ha,hs⟩,sEq.symm,
      List.mem_toFinset.mpr (List.get_mem ridges i),?_⟩
    exact Finset.mem_filter.mpr ⟨wEq.symm ▸ hBf,Finset.card_image_of_injective _ (injective v inA)⟩
  · intro t ht w hw
    have geom := (Finset.mem_filter.mp ht).2
    have inj := injective w (Finset.mem_filter.mp hw).1
    let B := (t.1.2.erase t.2).image w
    have rankB : B.card+1 = t.1.2.card := by
      dsimp only [B]
      rw [Finset.card_image_of_injective _ inj,Finset.card_erase_add_one geom.2.2.1]
    apply le_trans _ (finalLoad B)
    apply Nat.cast_le.mpr (Finset.card_le_card ?_)
    intro C hC
    obtain ⟨hC,sub⟩ := Finset.mem_filter.mp hC
    obtain ⟨hc,sz⟩ := Finset.mem_filter.mp hC
    exact Finset.mem_filter.mpr ⟨hc,sz.trans rankB.symm,sub⟩

end DesignThresholds.Damage
