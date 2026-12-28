module

public import DesignThresholds.PartiteCopyBalance
public import DesignThresholds.PartiteTopTerms

@[expose] public section

/-! Physical part-preserving signed copies. Each absolute unit of a signed
row gets an independent set of private coordinates. -/
noncomputable section
namespace DesignThresholds.PartiteLift.TopCopies
open Finset Template.Copies ReservePattern Replacement
open scoped Classical
variable {q r n : ℕ}

def partEquiv {X : Type*} (part : X→Fin q) (e : Finset X) (A : Finset (Fin q))
    (image : e.image part=A) (inj : Set.InjOn part (e : Set X)) : ↥e ≃ ↥A :=
  Equiv.ofBijective (fun v=>⟨part v,by rw [←image];exact mem_image_of_mem part v.property⟩)
    ⟨fun a b hab=>Subtype.ext (inj a.property b.property (congrArg Subtype.val hab)),fun i=>by
      obtain ⟨v,hv,eq⟩ := mem_image.mp (show i.val∈e.image part by rw [image];exact i.property)
      exact ⟨⟨v,hv⟩,Subtype.ext eq⟩⟩

section Shape
variable {X I : Type*} [DecidableEq X] [DecidableEq I]
variable (O : X↪Fin q×Fin n) (root : Finset (Fin q)) (row : I→Finset X)
variable (tp : ∀i,(row i).image (fun x=>(O x).1)=root)
variable (rb : ∀i,Set.InjOn (fun x=>(O x).1) (row i : Set X))

theorem fixed_inj : Set.InjOn Prod.fst ((fixed root : Finset (Position q)): Set (Position q)) := by
  have eq := face_parts root root root
  exact injOn_of_card_image_eq ((congrArg card eq).trans (card_fixed root).symm)

def rootMap (i : I) : ↥(fixed root) ≃ ↥(row i) :=
  (partEquiv Prod.fst (fixed root) root (face_parts root root root) (fixed_inj root)).trans
    (partEquiv (fun x=>(O x).1) (row i) root (tp i) (rb i)).symm

omit [DecidableEq X] [DecidableEq I] in
theorem rootMap_part (i : I) (v : ↥(fixed root)) : (O (rootMap O root row tp rb i v)).1=v.val.1 :=
  congrArg Subtype.val ((partEquiv (fun x=>(O x).1) (row i) root (tp i) (rb i)).apply_symm_apply ((partEquiv Prod.fst (fixed root) root (face_parts root root root) (fixed_inj root)) v))

def emb (i : I) := placePoint root i (row i) (rootMap O root row tp rb i)
def part (j : I×Position q) := j.2.1
def color : X⊕(I×Position q)→Fin q := Sum.elim (fun x=>(O x).1) part

omit [DecidableEq X] [DecidableEq I] in
theorem emb_part (i : I) (v : Position q) : color O (emb O root row tp rb i v)=v.1 := by
  by_cases fixed : v∈ReservePattern.fixed root
  · simpa only [emb,placePoint,Function.Embedding.coeFn_mk,dite_eq_left fixed,color,Sum.elim_inl] using rootMap_part O root row tp rb i ⟨v,fixed⟩
  · simp [emb,placePoint,fixed,color,part]

def pieces (pos : I→Bool) (i : I) :=
  familyMap (emb O root row tp rb i) (Named.gadget root r (pos i))

def shape (idx : Finset I) (pos : I→Bool) :=
  (idx.biUnion (pieces (r:=r) O root row tp rb pos)).image (Named.decode O)

theorem size (rank : root∈ordinary q r) (idx : Finset I) (pos : I→Bool) :
    (shape (r:=r) O root row tp rb idx pos).card ≤ idx.card*(q.choose r)^2 := by
  apply card_image_le.trans (card_biUnion_le_card_mul _ _ _ ?_)
  intro i _
  exact ((card_map _).le).trans (Named.gadget_bound root (pos i) rank)

theorem gadget_inj (pos : Bool) {e : Finset (Position q)} (he : e∈Named.gadget root r pos) :
    Set.InjOn Prod.fst (e : Set (Position q)) := by
  have req (f) (mem : e∈requests root r f) : Set.InjOn Prod.fst (e : Set (Position q)) := by
    obtain ⟨b,_,rfl⟩ := mem_map.mp mem
    apply injOn_of_card_image_eq
    exact (congrArg card (face_parts root f b)).trans (card_map _).symm
  cases pos with
  | false => exact req root he
  | true => obtain ⟨f,_,hf⟩ := mem_biUnion.mp he;exact req f hf

theorem shape_rows (rank : root∈ordinary q r) (idx : Finset I) (pos : I→Bool) {b}
    (hb : b∈shape (r:=r) O root row tp rb idx pos) :
    arity b=r ∧ b.2.Nonempty ∧ ∃i∈idx,b.1⊆(row i).map O := by
  obtain ⟨t,m,rfl⟩ := mem_image.mp hb
  obtain ⟨i,hi,e⟩ := mem_biUnion.mp m
  obtain ⟨s,hs,rfl⟩ := mem_map.mp e
  obtain ⟨v,hv,nf⟩ := Named.gadget_fresh root rank _ _ hs
  refine ⟨(Named.decode_arity O _).trans ((card_map _).trans (Named.gadget_rank root r (pos i) _ hs)),?_,i,hi,?_⟩
  · refine ⟨(i,v),mem_toRight.mpr (mem_map.mpr ⟨v,hv,?_⟩)⟩
    simp [emb,placePoint,nf]
  · intro x hx
    obtain ⟨o,ho,rfl⟩ := mem_map.mp hx
    exact mem_map.mpr ⟨o,old_inside root (rootMap O root row tp rb i) s (mem_toLeft.mp ho),rfl⟩

theorem shape_compatible (idx : Finset I) (pos : I→Bool) :
    Replacement.Compatible univ (fun i=>labelClass n (part i)) (shape (r:=r) O root row tp rb idx pos) := by
  have inj (t) (ht:t∈idx.biUnion (pieces (r:=r) O root row tp rb pos)) : Set.InjOn (color O) (t : Set (X⊕(I×Position q))) := by
    obtain ⟨i,_,e⟩ := mem_biUnion.mp ht
    obtain ⟨s,hs,rfl⟩ := mem_map.mp e
    intro x hx y hy eq
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    rw [emb_part,emb_part] at eq
    exact congrArg _ (gadget_inj root (pos i) hs ha hb eq)
  apply compatible_parts
  · intro b hb i hi y hy eq
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
    obtain ⟨o,ho,rfl⟩ := mem_map.mp hy
    exact Sum.inl_ne_inr (inj t ht (mem_toLeft.mp ho) (mem_toRight.mp hi) eq)
  · intro b hb i hi j hj eq
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
    exact Sum.inr.inj (inj t ht (mem_toRight.mp hi) (mem_toRight.mp hj) eq)


theorem realize_shape (rank : root∈ordinary q r) (idx : Finset I) (pos : I→Bool)
    (σ : I×Position q→Fin q×Fin n) (inj : Function.Injective σ) (off : ∀j o,σ j≠O o)
    (types : ∀j,(σ j).1=part j) :
    let E := (shape (r:=r) O root row tp rb idx pos).image (realize σ)
    E⊆partite q n r ∧ (fun e=>indicator E e-∑i∈idx,(if pos i then (1:ℤ) else -1)*indicator {(row i).map O} e)∈balancedGroup q r n := by
  intro E
  let ψ := Named.evaluation O σ inj off
  let φ (i : I) := (emb O root row tp rb i).trans ψ
  let J (i : I) := familyMap (φ i) (Named.gadget root r (pos i))
  have parts (i) (v) : (φ i v).1=v.1 := by
    have rel (x : X⊕(I×Position q)) : (ψ x).1=color O x := by cases x with
      | inl o => rfl
      | inr j => exact types j
    exact (rel _).trans (emb_part O root row tp rb i v)
  have image (i) : familyMap ψ (pieces (r:=r) O root row tp rb pos i)=J i := by
    unfold pieces familyMap J
    rw [map_map]
    congr 1
    exact Function.Embedding.ext fun t=>map_map .. 
  have unite : E=idx.biUnion J := by
    ext e
    constructor
    · intro he
      obtain ⟨b,hb,rfl⟩ := mem_image.mp he
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
      obtain ⟨i,hi,mem⟩ := mem_biUnion.mp ht
      rw [Named.realize_decode O t σ inj off]
      exact mem_biUnion.mpr ⟨i,hi,image i ▸ mem_map.mpr ⟨t,mem,rfl⟩⟩
    · intro he
      obtain ⟨i,hi,mem⟩ := mem_biUnion.mp he
      rw [←image] at mem
      obtain ⟨t,ht,rfl⟩ := mem_map.mp mem
      exact mem_image.mpr ⟨Named.decode O t,mem_image_of_mem _ (mem_biUnion.mpr ⟨i,hi,ht⟩),Named.realize_decode O t σ inj off⟩
  have apart (i) (_ : i∈idx) (j) (_ : j∈idx) (ne:i≠j) : Disjoint (J i) (J j) := by
    rw [←image,←image]
    apply (disjoint_map _).mpr
    exact named_disjoint root ne (rootMap O root row tp rb i) (rootMap O root row tp rb j) _ _ (Named.gadget_fresh root rank (pos i))
  have roots (i) : (fixed root).map (φ i)=(row i).map O := by
    rw [show (fixed root).map (φ i)=((fixed root).map (emb O root row tp rb i)).map ψ from (map_map ..).symm,
      emb,root_image,map_map]
    rfl
  refine ⟨?_,?_⟩
  · intro e he
    obtain ⟨i,_,mem⟩ := mem_biUnion.mp (unite ▸ he)
    obtain ⟨s,hs,rfl⟩ := mem_map.mp mem
    refine mem_partite.mpr ⟨(card_map _).trans (Named.gadget_rank root r (pos i) _ hs),?_⟩
    have eq : (s.map (φ i)).image Prod.fst=s.image Prod.fst := by
      rw [map_eq_image,image_image];exact image_congr (fun x _=>parts i x)
    exact (congrArg card eq).trans ((card_image_of_injOn (gadget_inj root (pos i) hs)).trans (Named.gadget_rank root r (pos i) _ hs))
  · let a (i : I) (e : Physical q n) := indicator (J i) e-(if pos i then (1:ℤ) else -1)*indicator {(row i).map O} e
    have all : ∀ i∈idx,a i∈balancedGroup q r n := fun i _=>by
      have h := copy_balanced root rank (φ i) (parts i) (pos i)
      simpa only [roots i,J,a] using h
    have sum := (balancedGroup q r n).sum_mem all
    convert sum using 1
    funext t
    rw [unite,←indicator_union idx J apart,Finset.sum_apply,←sum_sub_distrib]

end Shape
end DesignThresholds.PartiteLift.TopCopies
