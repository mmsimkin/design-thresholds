module

public import DesignThresholds.ReserveDiscrepancy
public import DesignThresholds.ReserveThinning

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Named assignments through an ordered root give ordered physical trees for reserve thinning. -/
noncomputable section
namespace DesignThresholds.ReservePattern
open ReserveThinning

variable {q r : ℕ} {R : Finset (Fin q)} {V : Type*} [DecidableEq V]
variable {a : ↥(fixed R) ↪ V} {alphabet : ↥(free R r) → Finset V} {w : ↥(free R r) → V}

private def readLabel (a : ↥(fixed R) ↪ V) (w : ↥(free R r) → V) (j : ↥(domain R r)) : V :=
  if h : j.val ∈ fixed R then a ⟨_,h⟩ else w ⟨_,(Finset.mem_union.mp j.prop).resolve_left h⟩

omit [DecidableEq V] in
private theorem readFixed (j : ↥(fixed R)) :
    readLabel a w ⟨j,Finset.mem_union_left _ j.prop⟩ = a j := by simp [readLabel,j.prop]

omit [DecidableEq V] in
private theorem readFree (j : ↥(free R r)) :
    readLabel a w ⟨j,Finset.mem_union_right _ j.prop⟩ = w j := by
  simp [readLabel,Finset.disjoint_left.mp (free_disjoint_fixed R r) j.prop]

private theorem readInj (hw : w ∈ rootedPool R r a alphabet) : Function.Injective (readLabel a w) := by
  obtain ⟨_,inj,off⟩ := Finset.mem_filter.mp hw
  intro i j h
  unfold readLabel at h
  split at h <;> split at h
  · exact Subtype.ext (congrArg (Subtype.val : ↥(fixed R) → _) (a.injective h))
  · exact False.elim (off _ (h ▸ Finset.mem_map.mpr ⟨_,Finset.mem_univ _,rfl⟩))
  · exact False.elim (off _ (h.symm ▸ Finset.mem_map.mpr ⟨_,Finset.mem_univ _,rfl⟩))
  · exact Subtype.ext (congrArg (Subtype.val : ↥(free R r) → _) (inj h))

private abbrev Face (q r : ℕ) := ↥(ordinary q r)

private def pos (hR : R.card = r) (F : Face q r) (i : Fin q) : ↥(domain R r) :=
  ⟨point R F i, by
    rw [domain,← positions_eq R hR]
    exact Finset.mem_biUnion.mpr ⟨F,F.prop,Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩⟩

private def chart (hR : R.card = r) (hw : w ∈ rootedPool R r a alphabet) (F : Face q r) : Fin q ↪ V :=
  ⟨fun i => readLabel a w (pos hR F i), fun _ _ h => (point R F).injective (congrArg Subtype.val (readInj hw h))⟩

private abbrev base (hR : R.card = r) : Face q r := ⟨R,mem_ordinary.mpr hR⟩

private theorem sameAt (hR : R.card = r) (hw : w ∈ rootedPool R r a alphabet)
    (F : Face q r) {i : Fin q} (hi : i ∈ F.val) : chart hR hw F i = chart hR hw (base hR) i := by
  apply congrArg (readLabel a w)
  apply Subtype.ext
  simp [pos,point,tag,hi]

private theorem sameFace (hR : R.card = r) (hw : w ∈ rootedPool R r a alphabet)
    (F : Face q r) : F.val.map (chart hR hw F) = F.val.map (chart hR hw (base hR)) := by
  simp only [Finset.map_eq_image]
  exact Finset.image_congr (fun i hi => sameAt hR hw F hi)

private theorem chartFace (hR : R.card = r) (hw : w ∈ rootedPool R r a alphabet)
    (F : Face q r) (I : Finset (Fin q)) :
    physicalFace R r a w (face R F I) = I.map (chart hR hw F) := by
  ext v
  constructor
  · intro hv
    rcases Finset.mem_union.mp hv with hx | hx
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨i,hi,eq⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hj).2
      refine Finset.mem_map.mpr ⟨i,hi,?_⟩
      change readLabel a w (pos hR F i) = _
      rw [← readFixed (a := a) (w := w) j]
      exact congrArg (readLabel a w) (Subtype.ext eq)
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨i,hi,eq⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hj).2
      refine Finset.mem_map.mpr ⟨i,hi,?_⟩
      change readLabel a w (pos hR F i) = _
      rw [← readFree (a := a) (w := w) j]
      exact congrArg (readLabel a w) (Subtype.ext eq)
  · intro hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hv
    have hpos : point R F i ∈ face R F I := Finset.mem_map.mpr ⟨i,hi,rfl⟩
    rcases Finset.mem_union.mp (pos hR F i).prop with h | h
    · apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨⟨_,h⟩,by simpa [coordinates] using! hpos,(readFixed _).symm⟩
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨⟨_,h⟩,by simpa [coordinates] using! hpos,(readFree _).symm⟩

private theorem baseFace (hR : R.card = r) (hw : w ∈ rootedPool R r a alphabet) :
    R.map (chart hR hw (base hR)) = Finset.univ.map a := by
  ext v
  constructor
  · intro hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hv
    let j : ↥(fixed R) := ⟨_,Finset.mem_map.mpr ⟨i,hi,rfl⟩⟩
    exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,(readFixed j).symm⟩
  · intro hv
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨i,hi,eq⟩ := Finset.mem_map.mp j.prop
    refine Finset.mem_map.mpr ⟨i,hi,?_⟩
    change readLabel a w (pos hR (base hR) i) = _
    rw [← readFixed (a := a) (w := w) j]
    exact congrArg (readLabel a w) (Subtype.ext eq)

private theorem outside_in_X (hR : R.card = r) (hw : w ∈ rootedPool R r a alphabet)
    {X : Finset (Finset V)} (survives : rootedFaces R r a w ⊆ X)
    (F I : Face q r) (ne : I ≠ F) : I.val.map (chart hR hw F) ∈ X := by
  apply survives
  apply Finset.mem_image.mpr
  refine ⟨face R F I, Finset.mem_biUnion.mpr ⟨F,F.prop,Finset.mem_map.mpr ⟨I,?_,rfl⟩⟩,chartFace hR hw F I⟩
  exact Finset.mem_erase.mpr ⟨fun h => ne (Subtype.ext h),I.prop⟩

private def enumerate (F : Face q r) : Fin (q-r) ≃ ↥(Finset.univ \ F.val) :=
  (Fintype.equivFinOfCardEq (by
    simp [mem_ordinary.mp F.prop])).symm

private def differenceOrder (F : Face q r) (b : Fin q ↪ V) {B C : Finset V}
    (hb : Finset.univ.map b = B) (hc : F.val.map b = C) : Fin (q-r) ≃ ↥(B \ C) :=
  (enumerate F).trans (Equiv.ofBijective (fun i => ⟨b i,by
    rw [← hb,← hc,← Finset.map_sdiff]
    exact Finset.mem_map.mpr ⟨i,i.prop,rfl⟩⟩) (by
      constructor
      · intro i j h
        exact Subtype.ext (b.injective (congrArg Subtype.val h))
      · intro v
        obtain ⟨v,hv⟩ := v
        rw [← hb,← hc,← Finset.map_sdiff] at hv
        obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hv
        exact ⟨⟨i,hi⟩,rfl⟩))

private abbrev rootSet (a : ↥(fixed R) ↪ V) := Finset.univ.map a

private theorem otherIndex {b : Fin q ↪ V} {e B : Finset V} (hR : R.card = r)
    (hb : Finset.univ.map b = B) (he : R.map b = e) {f : Finset V}
    (hf : f ∈ others r e B) : ∃ F : Face q r, F ≠ base hR ∧ F.val.map b = f := by
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hf
  rw [← hb, Finset.powersetCard_map] at mem
  obtain ⟨F,hF,eq⟩ := Finset.mem_map.mp mem
  exact ⟨⟨F,mem_ordinary.mpr (Finset.mem_powersetCard.mp hF).2⟩, fun h =>
    ne (eq.symm.trans ((congrArg (fun f : Face q r => f.val.map b) h).trans he)),eq⟩

private theorem otherMem {b : Fin q ↪ V} {e B : Finset V} (hR : R.card = r)
    (hb : Finset.univ.map b = B) (he : R.map b = e) (F : Face q r) (hF : F ≠ base hR) :
    F.val.map b ∈ others r e B := by
  apply Finset.mem_erase.mpr
  refine ⟨fun eq => hF (Subtype.ext (Finset.map_inj.mp (eq.trans he.symm))),?_⟩
  rw [← hb,Finset.powersetCard_map]
  exact Finset.mem_map.mpr ⟨F,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,mem_ordinary.mp F.prop⟩,rfl⟩

/-- All source block images lie in the chosen physical block universe. This
is automatic in the complete ordinary and partite settings below. -/
private def HasBlocks (H : Finset (Finset V)) (hR : R.card = r) (hw : w ∈ rootedPool R r a alphabet) :=
  ∀ F : Face q r, Finset.univ.map (chart hR hw F) ∈ H

private theorem centralMem (hR : R.card = r) (hw : w ∈ rootedPool R r a alphabet)
    {H X : Finset (Finset V)} (blocks : HasBlocks H hR hw) (survives : rootedFaces R r a w ⊆ X) :
    Finset.univ.map (chart hR hw (base hR)) ∈ central H X r (rootSet a) := by
  let b := chart hR hw (base hR)
  refine Finset.mem_filter.mpr ⟨blocks (base hR),?_,?_⟩
  · rw [rootSet,← baseFace hR hw,Finset.powersetCard_map]
    exact Finset.mem_map.mpr ⟨R,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hR⟩,rfl⟩
  · intro f hf
    obtain ⟨F,ne,rfl⟩ := otherIndex (b := b) hR rfl (baseFace hR hw) hf
    exact outside_in_X hR hw survives _ _ ne

private theorem childMem (hR : R.card = r) (hw : w ∈ rootedPool R r a alphabet)
    {H X : Finset (Finset V)} (blocks : HasBlocks H hR hw) (survives : rootedFaces R r a w ⊆ X)
    (F : Face q r) (ne : F ≠ base hR) : Finset.univ.map (chart hR hw F) ∈
      extensions H X r (F.val.map (chart hR hw (base hR))) := by
  refine Finset.mem_filter.mpr ⟨blocks F,?_,?_⟩
  · rw [← sameFace hR hw F,Finset.powersetCard_map]
    exact Finset.mem_map.mpr ⟨F,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,mem_ordinary.mp F.prop⟩,rfl⟩
  · intro f hf
    rw [Finset.powersetCard_map] at hf
    obtain ⟨I,hi,rfl⟩ := Finset.mem_map.mp hf
    let J : Face q r := ⟨I,mem_ordinary.mpr (Finset.mem_powersetCard.mp hi).2⟩
    change J.val.map (chart hR hw F) ∈ X
    by_cases eq : J = F
    · rw [eq,sameFace]
      exact outside_in_X hR hw survives _ _ ne
    · exact outside_in_X hR hw survives F J eq

private def Represents (hR : R.card = r) (hw : w ∈ rootedPool R r a alphabet)
    {H X : Finset (Finset V)} (t : OrderedTree H X r (q-r) (rootSet a)) : Prop :=
  let b := chart hR hw (base hR)
  Finset.univ.map b = t.1.1.val ∧
    (∀ j, (t.2.1 j).val = b (enumerate (base hR) j)) ∧
    ∀ F : Face q r, F ≠ base hR → ∀ f : others r (rootSet a) t.1.1.val, F.val.map b = f.val →
      ∀ j, (t.2.2 f j).val = chart hR hw F (enumerate F j)

private theorem existsTree (hR : R.card = r) (hw : w ∈ rootedPool R r a alphabet)
    {H X : Finset (Finset V)} (blocks : HasBlocks H hR hw) (survives : rootedFaces R r a w ⊆ X) :
    ∃ t : OrderedTree H X r (q-r) (rootSet a), Represents hR hw t := by
  classical
  let b := chart hR hw (base hR)
  let center : central H X r (rootSet a) := ⟨Finset.univ.map b,centralMem hR hw blocks survives⟩
  choose index different eq using fun f : others r (rootSet a) center.val =>
    otherIndex (b := b) hR (B := center.val) rfl (baseFace hR hw) f.prop
  let child (f : others r (rootSet a) center.val) : extensions H X r f.val :=
    ⟨Finset.univ.map (chart hR hw (index f)),eq f ▸ childMem hR hw blocks survives (index f) (different f)⟩
  let orders (f : others r (rootSet a) center.val) :=
    differenceOrder (index f) (chart hR hw (index f)) (B := (child f).val) rfl ((sameFace hR hw _).trans (eq f))
  let t : OrderedTree H X r (q-r) (rootSet a) :=
    ⟨⟨center,child⟩,differenceOrder (base hR) b rfl (baseFace hR hw),orders⟩
  refine ⟨t,rfl,fun _ => rfl,?_⟩
  intro F _ f h
  have id : index f = F := Subtype.ext (Finset.map_inj.mp ((eq f).trans h.symm))
  intro j
  change chart hR hw (index f) (enumerate (index f) j) = _
  rw [id]

private theorem base_agrees {z : ↥(free R r) → V} (hR : R.card = r)
    (hw : w ∈ rootedPool R r a alphabet) (hz : z ∈ rootedPool R r a alphabet)
    {H X : Finset (Finset V)} {t : OrderedTree H X r (q-r) (rootSet a)}
    (tw : Represents hR hw t) (tz : Represents hR hz t) :
    chart hR hw (base hR) = chart hR hz (base hR) := by
  ext i
  by_cases h : i ∈ R
  · let j : ↥(fixed R) := ⟨_,Finset.mem_map.mpr ⟨i,h,rfl⟩⟩
    exact (readFixed (a := a) (w := w) j).trans (readFixed (w := z) j).symm
  · let j : ↥(Finset.univ \ R) := ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,h⟩⟩
    have eq := (tw.2.1 ((enumerate (base hR)).symm j)).symm.trans (tz.2.1 _)
    simpa [j] using eq

private theorem tree_unique {z : ↥(free R r) → V} (hR : R.card = r)
    (hw : w ∈ rootedPool R r a alphabet) (hz : z ∈ rootedPool R r a alphabet)
    {H X : Finset (Finset V)} {t : OrderedTree H X r (q-r) (rootSet a)}
    (tw : Represents hR hw t) (tz : Represents hR hz t) : w = z := by
  have bEq := base_agrees hR hw hz tw tz
  funext j
  obtain ⟨F,hF,hj⟩ := Finset.mem_biUnion.mp j.prop
  obtain ⟨i,hi,ep⟩ := Finset.mem_map.mp hj
  let G : Face q r := ⟨F,hF⟩
  have eq : chart hR hw G i = chart hR hz G i := by
    by_cases eG : G = base hR
    · rw [eG,bEq]
    · let f : others r (rootSet a) t.1.1.val :=
        ⟨G.val.map (chart hR hw (base hR)),otherMem hR tw.1 (baseFace hR hw) G eG⟩
      let k : ↥(Finset.univ \ G.val) := ⟨i,hi⟩
      have eq := (tw.2.2 G eG f rfl ((enumerate G).symm k)).symm.trans
        (tz.2.2 G eG f (by rw [← bEq]) _)
      simpa [k] using eq
  have same : pos hR G i = ⟨j,Finset.mem_union_right _ j.prop⟩ := Subtype.ext ep
  change readLabel a w (pos hR G i) = readLabel a z (pos hR G i) at eq
  simpa only [same,readFree] using eq

private theorem freshValue (hR : R.card = r) (hw : w ∈ rootedPool R r a alphabet)
    {H X : Finset (Finset V)} {t : OrderedTree H X r (q-r) (rootSet a)} (ht : Represents hR hw t)
    (f : others r (rootSet a) t.1.1.val) {v : V} (hv : v ∈ (t.1.2 f).val \ f.val) :
    ∃ F : Face q r, F ≠ base hR ∧ F.val.map (chart hR hw (base hR)) = f.val ∧
      ∃ i : Fin q, i ∉ F.val ∧ chart hR hw F i = v := by
  obtain ⟨F,ne,eq⟩ := otherIndex hR ht.1 (baseFace hR hw) f.prop
  let j := (t.2.2 f).symm ⟨v,hv⟩
  refine ⟨F,ne,eq,enumerate F j,(Finset.mem_sdiff.mp (enumerate F j).prop).2,?_⟩
  simpa [j] using (ht.2.2 F ne f eq j).symm

private theorem tree_fresh (hR : R.card = r) (hw : w ∈ rootedPool R r a alphabet)
    {H X : Finset (Finset V)} {t : OrderedTree H X r (q-r) (rootSet a)} (ht : Represents hR hw t) :
    Fresh t := by
  constructor
  · intro f
    apply Finset.disjoint_left.mpr
    intro v hv hcentral
    obtain ⟨F,ne,_,i,hi,eq⟩ := freshValue hR hw ht f hv
    rw [← ht.1] at hcentral
    obtain ⟨k,_,eq'⟩ := Finset.mem_map.mp hcentral
    have tags := congrArg (fun j : ↥(domain R r) => j.val.2) (readInj hw (eq.trans eq'.symm))
    have ne' : F.val ≠ R := fun h => ne (Subtype.ext h)
    simp [pos,point,tag,hi,ne'] at tags
  · intro f g hfg
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    obtain ⟨F,_,ef,i,hi,eq⟩ := freshValue hR hw ht f hv
    obtain ⟨G,_,eg,j,hj,eq'⟩ := freshValue hR hw ht g hv'
    have ne : F.val ≠ G.val := fun h => hfg (Subtype.ext (ef.symm.trans ((congrArg (Finset.map _) h).trans eg)))
    have ep : point R F i = point R G j := congrArg Subtype.val (readInj hw (eq.trans eq'.symm))
    apply Finset.disjoint_left.mp (groups_disjoint R ne)
      (Finset.mem_map.mpr ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩)
    exact Finset.mem_map.mpr ⟨j,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj⟩,ep.symm⟩

/-- An injective rooted placement with all required faces in X determines one fresh
ordered physical tree. The root embedding is fixed before counting. -/
theorem named_count_le_ordered (hR : R.card = r) (a : ↥(fixed R) ↪ V) (alphabet : ↥(free R r) → Finset V)
    (H X : Finset (Finset V))
    (available : ∀ w ∈ rootedPool R r a alphabet, rootedFaces R r a w ⊆ X →
      ∀ F ∈ ordinary q r, physicalFace R r a w (block R F) ∈ H) :
    Pattern.count (rootedPool R r a alphabet) (rootedFaces R r a) X ≤
      (assignments H X r (q-r) (Finset.univ.map a) (fun _ => True)).card := by
  classical
  let A := (rootedPool R r a alphabet).filter (fun w => rootedFaces R r a w ⊆ X)
  have exists' (v : ↥A) : ∃ t : OrderedTree H X r (q-r) (rootSet a),
      Represents hR (Finset.mem_filter.mp v.prop).1 t := by
    obtain ⟨hw,hs⟩ := Finset.mem_filter.mp v.prop
    have blocks : HasBlocks H hR hw := by
      intro F
      rw [← chartFace hR hw F Finset.univ]
      exact available v hw hs F F.prop
    exact existsTree hR hw blocks hs
  choose tr rep using exists'
  let B := assignments H X r (q-r) (Finset.univ.map a) (fun _ => True)
  let enc (v : ↥A) : ↥B := ⟨tr v,by
    simpa [B,assignments] using tree_fresh hR (Finset.mem_filter.mp v.prop).1 (rep v)⟩
  have inj : Function.Injective enc := by
    intro i j h
    have e : tr i = tr j := congrArg Subtype.val h
    exact Subtype.ext (tree_unique hR (Finset.mem_filter.mp i.prop).1 (Finset.mem_filter.mp j.prop).1
      (rep i) (e ▸ rep j))
  simpa only [Fintype.card_coe] using! Fintype.card_le_of_injective enc inj

/-- The physical thinning expectation at an undamaged ordered root, measured directly
by the named assignment count in the surviving reserve. -/
theorem expected_of_named (hR : R.card = r) (a : ↥(fixed R) ↪ V) (alphabet : ↥(free R r) → Finset V)
    (H X : Finset (Finset V)) {n : ℕ} (hn : 0 < n) (size : ∀ b ∈ H, b.card = q)
    (available : ∀ w ∈ rootedPool R r a alphabet, rootedFaces R r a w ⊆ X →
      ∀ F ∈ ordinary q r, physicalFace R r a w (block R F) ∈ H) {pStar : ℝ}
    (undamaged : pStar/2*(n:ℝ)^((q-r)*q.choose r) ≤
      Pattern.count (rootedPool R r a alphabet) (rootedFaces R r a) X) :
    pStar/(2*((q-r).factorial:ℝ)^(q.choose r))*(n:ℝ)^(q-r) ≤
      VariableBernoulli.expect X (inclusion H X r n (q-r))
        (fun Y => ((central H Y r (Finset.univ.map a)).card : ℝ)) := by
  have le : r ≤ q := by simpa [hR] using Finset.card_le_univ R
  have eq : r + (q-r) = q := by omega
  have cnt := named_count_le_ordered hR a alphabet H X available
  have bound := expected_of_undamaged H X r n (q-r) (Finset.univ.map a)
    (fun b hb => (size b hb).trans eq.symm) hn (fun _ => True) (pStar := pStar) (by
      rw [eq]
      exact undamaged.trans (by exact_mod_cast cnt))
  simpa only [eq] using bound

/-- Ordinary q-blocks. Only the named count through the fixed ordered root is assumed. -/
theorem expected_named_ordinary {n : ℕ} (hR : R.card = r) (hn : 0 < n) (a : ↥(fixed R) ↪ Fin n)
    (X : Finset (Finset (Fin n))) {pStar : ℝ} (undamaged : pStar/2*(n:ℝ)^((q-r)*q.choose r) ≤
      Pattern.count (rootedPool R r a (ordinaryAlphabet R r n)) (rootedFaces R r a) X) :
    pStar/(2*((q-r).factorial:ℝ)^(q.choose r))*(n:ℝ)^(q-r) ≤
      VariableBernoulli.expect X (inclusion (ordinary n q) X r n (q-r))
        (fun Y => ((central (ordinary n q) Y r (Finset.univ.map a)).card : ℝ)) := by
  apply expected_of_named hR a _ _ X hn (fun _ hb => mem_ordinary.mp hb) _ undamaged
  intro w hw _ F hF
  rw [block,chartFace hR hw ⟨F,hF⟩]
  simp

/-- Partite q-blocks. Both the ordered root and each named free position have
their specified part. The thinning normalization uses the size of one part. -/
theorem expected_named_partite {n : ℕ} (hR : R.card = r) (hn : 0 < n) (a : ↥(fixed R) ↪ Fin q × Fin n)
    (part : ∀ j, (a j).1 = j.val.1) (X : Finset (Finset (Fin q × Fin n))) {pStar : ℝ}
    (undamaged : pStar/2*(n:ℝ)^((q-r)*q.choose r) ≤
      Pattern.count (rootedPool R r a (partiteAlphabet R r n)) (rootedFaces R r a) X) :
    pStar/(2*((q-r).factorial:ℝ)^(q.choose r))*(n:ℝ)^(q-r) ≤
      VariableBernoulli.expect X (inclusion (partite q n q) X r n (q-r))
        (fun Y => ((central (partite q n q) Y r (Finset.univ.map a)).card : ℝ)) := by
  apply expected_of_named hR a _ _ X hn (fun _ hb => (mem_partite.mp hb).1) _ undamaged
  intro w hw _ F hF
  let G : Face q r := ⟨F,hF⟩
  have color (i : Fin q) : (chart hR hw G i).1 = i := by
    rcases Finset.mem_union.mp (pos hR G i).prop with h | h
    · exact (congrArg Prod.fst (readFixed (a := a) (w := w) ⟨_,h⟩)).trans (part _)
    · let j : ↥(free R r) := ⟨_,h⟩
      have hj := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hw).1 j
      obtain ⟨k,_,e⟩ := Finset.mem_map.mp hj
      exact (congrArg Prod.fst (readFree (a := a) (w := w) j)).trans (congrArg Prod.fst e).symm
  rw [block,chartFace hR hw G,mem_partite]
  refine ⟨by simp,?_⟩
  simp [Finset.map_eq_image,Finset.image_image,Function.comp_def,color]

end DesignThresholds.ReservePattern
