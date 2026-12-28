module

public import DesignThresholds.CopyCongruence
public import DesignThresholds.RecordPlacement
public import Mathlib.Data.Finset.Sum

@[expose] public section

/-! A family of rooted signed copies with a common list of filling variables
and private variables indexed by the signed occurrence. -/
noncomputable section
namespace DesignThresholds.Template.Copies.Named
open ReservePattern Signed

variable {q r : ℕ} {O W I V : Type*}
abbrev Vars (W I : Type*) (q : ℕ) := W ⊕ (I × Position q)

/-- Recover the fixed physical labels and the names of the variables. -/
def decode {K : Type*} (old : O ↪ V) (s : Finset (O ⊕ K)) : Replacement.NamedSet K V :=
  (s.toLeft.map old,s.toRight)

theorem decode_arity {K : Type*} (old : O ↪ V) (s : Finset (O ⊕ K)) :
    Replacement.arity (decode old s) = s.card := by simp [decode,Replacement.arity,Finset.card_toLeft_add_card_toRight]

def evaluation (old : O ↪ V) {K : Type*} (σ : K → V) (inj : Function.Injective σ)
    (off : ∀ i o, σ i ≠ old o) : O ⊕ K ↪ V := ⟨Sum.elim old σ,by
  rintro (x|x) (y|y) h
  · exact congrArg Sum.inl (old.injective h)
  · exact (off y x h.symm).elim
  · exact (off x y h).elim
  · exact congrArg Sum.inr (inj h)⟩

theorem realize_decode {K : Type*} [DecidableEq V] (old : O ↪ V) (s : Finset (O ⊕ K)) (σ : K → V)
    (inj : Function.Injective σ) (off : ∀ i o, σ i ≠ old o) :
    Replacement.realize σ (decode old s) = s.map (evaluation old σ inj off) := by
  ext v
  simp only [decode,Replacement.realize,Finset.mem_union,Finset.mem_map,Finset.mem_image,
    Finset.mem_toLeft,Finset.mem_toRight]
  constructor
  · rintro (⟨o,ho,rfl⟩|⟨x,hx,rfl⟩)
    · exact ⟨.inl o,ho,rfl⟩
    · exact ⟨.inr x,hx,rfl⟩
  · rintro ⟨o|x,ht,rfl⟩
    · exact Or.inl ⟨o,ht,rfl⟩
    · exact Or.inr ⟨x,ht,rfl⟩

def gadget (root : Finset (Fin q)) (r : ℕ) (pos : Bool) :=
  if pos then positive (r:=r) root else negative (r:=r) root

private theorem request_rank (root : Finset (Fin q)) (r : ℕ) (f : Finset (Fin q)) (t)
    (ht : t ∈ requests root r f) : t.card=r := by
  rw [requests_eq_boundary] at ht
  exact (Finset.mem_powersetCard.mp (Finset.mem_erase.mp ht).2).2

theorem gadget_rank (root : Finset (Fin q)) (r : ℕ) (pos : Bool) (t) (ht : t ∈ gadget root r pos) : t.card=r := by
  cases pos with
  | false => exact request_rank root r root t ht
  | true =>
    obtain ⟨f,_,hf⟩ := Finset.mem_biUnion.mp ht
    exact request_rank root r f t hf

theorem gadget_fresh (root : Finset (Fin q)) (rank : root∈ordinary q r)
    (pos : Bool) (t) (ht : t ∈ gadget root r pos) : ∃ x∈t, x∉fixed root := by
  have h : t∈negative (r:=r) root ∨ t∈positive (r:=r) root := by cases pos <;> simp_all [gadget]
  obtain ⟨x,hx,_,off⟩ := copy_uses_private root h rank
  exact ⟨x,hx,off⟩

theorem gadget_bound (root : Finset (Fin q)) (pos : Bool) (rank : root∈ordinary q r) :
    (gadget root r pos).card ≤ (q.choose r)^2 := by
  have h (f : Finset (Fin q)) : (requests root r f).card ≤ q.choose r := by
    rw [←card_ordinary]
    exact (Finset.card_map _).le.trans (Finset.card_le_card (Finset.erase_subset ..))
  cases pos with
  | false =>
    have positive : 1≤q.choose r := by
      rw [←card_ordinary]
      exact Finset.card_pos.mpr ⟨root,rank⟩
    exact (h root).trans (by nlinarith)
  | true =>
    change (((ordinary q r).erase root).biUnion _).card ≤ _
    apply (Finset.card_biUnion_le ..).trans
    apply (Finset.sum_le_sum (fun f _ => h f)).trans
    simpa [sq] using Nat.mul_le_mul_right (q.choose r)
      ((Finset.card_le_card (Finset.erase_subset (a:=root) (s:=ordinary q r))).trans_eq (card_ordinary q r))

variable (root : Finset (Fin q)) (row : I → Finset (O ⊕ W)) (g : ∀ i, fixed root ≃ row i)

def atom (i : I) : Position q ↪ O ⊕ Vars W I q :=
  (placePoint root i (row i) (g i)).trans (Equiv.sumAssoc O W (I×Position q)).toEmbedding

def bundle (pos : I→Bool) (i : I) := familyMap (atom root row g i) (gadget root r (pos i))
def family (idx : Finset I) (pos : I→Bool) : Finset (Finset (O ⊕ Vars W I q)) := by
  classical
  exact idx.biUnion (bundle (r:=r) root row g pos)

def pattern [DecidableEq V] (old : O ↪ V) (idx : Finset I) (pos : I→Bool) : Finset (Replacement.NamedSet (Vars W I q) V) := by
  classical
  exact (family (r:=r) root row g idx pos).image (decode old)

theorem bundle_disjoint (rank : root∈ordinary q r) (pos : I→Bool) {i j : I} (ne : i≠j) :
    Disjoint (bundle (r:=r) root row g pos i) (bundle (r:=r) root row g pos j) := by
  let assoc := (Equiv.sumAssoc O W (I×Position q)).toEmbedding
  have eq (k) : bundle (r:=r) root row g pos k = familyMap assoc
      (familyMap (placePoint root k (row k) (g k)) (gadget root r (pos k))) := by
    unfold bundle familyMap
    rw [Finset.map_map]
    congr 1
    apply Function.Embedding.ext
    intro S
    exact (Finset.map_map ..).symm
  rw [eq,eq]
  exact (Finset.disjoint_map _).mpr (named_disjoint root ne (g i) (g j) _ _ (gadget_fresh root rank (pos i)))

/-- All raw ingredient labels, including reusable filling variables, sit in
one summand. No copy variable belongs to that summand. -/
def seed : (O ⊕ W) ↪ O ⊕ Vars W I q :=
  (Function.Embedding.inl : O⊕W ↪ (O⊕W)⊕(I×Position q)).trans
    (Equiv.sumAssoc O W (I×Position q)).toEmbedding

theorem atom_root (i : I) :
    (fixed root).map (atom root row g i) = (row i).map (seed (I:=I) (q:=q)) := by
  rw [atom,←Finset.map_map,root_image,Finset.map_map]
  rfl

theorem bundle_uniform (pos : I→Bool) {i} {B} (mem : B∈bundle (r:=r) root row g pos i) :
    B.card=r := by
  obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp mem
  exact (Finset.card_map _).trans (gadget_rank root r (pos i) _ ht)

theorem bundle_old (pos : I→Bool) {i B v} (mem : B∈bundle (r:=r) root row g pos i)
    (inside : seed (O:=O) (W:=W) (I:=I) (q:=q) v ∈ B) : v∈row i := by
  obtain ⟨t,_,rfl⟩ := Finset.mem_map.mp mem
  change seed v ∈ t.map (atom root row g i) at inside
  obtain ⟨x,hx,eq⟩ := Finset.mem_map.mp inside
  exact old_inside root (g i) t (Finset.mem_map.mpr ⟨x,hx,(Equiv.sumAssoc O W _).injective eq⟩)

theorem bundle_private (rank : root∈ordinary q r) (pos : I→Bool) {i B}
    (mem : B∈bundle (r:=r) root row g pos i) :
    ∃ x : Position q, Sum.inr (Sum.inr (i,x)) ∈ B := by
  obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp mem
  obtain ⟨x,hx,xf⟩ := gadget_fresh root rank _ _ ht
  exact ⟨x,Finset.mem_map.mpr ⟨x,hx,by simp [atom,placePoint,xf]⟩⟩

theorem pattern_bound [DecidableEq V] (old : O ↪ V) (idx : Finset I) (pos : I→Bool)
    (rank : root∈ordinary q r) :
    (pattern (r:=r) root row g old idx pos).card ≤ idx.card*(q.choose r)^2 := by
  classical
  apply Finset.card_image_le.trans
  apply (Finset.card_biUnion_le ..).trans
  apply (Finset.sum_le_sum (g := fun _ => (q.choose r)^2) ?_).trans_eq
  · simp
  · intro i _
    exact (Finset.card_map _).le.trans (gadget_bound root (pos i) rank)

theorem pattern_rows [DecidableEq V] (old : O ↪ V) (idx : Finset I) (pos : I→Bool)
    (rank : root∈ordinary q r) {t} (ht : t∈pattern (r:=r) root row g old idx pos) :
    Replacement.arity t=r ∧ t.2.Nonempty ∧
      ∃ i∈idx, ∀ x∈t.1, ∃ o : O, old o=x ∧ Sum.inl o∈row i := by
  classical
  obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨i,hi,bund⟩ := Finset.mem_biUnion.mp hB
  refine ⟨(decode_arity old B).trans (bundle_uniform root row g pos bund),?_,i,hi,?_⟩
  · obtain ⟨x,hx⟩ := bundle_private root row g rank pos bund
    exact ⟨Sum.inr (i,x),Finset.mem_toRight.mpr hx⟩
  · intro x hx
    obtain ⟨o,ho,rfl⟩ := Finset.mem_map.mp hx
    exact ⟨o,rfl,bundle_old root row g pos bund (Finset.mem_toLeft.mp ho)⟩

/-- A placed signed copy minus its signed raw ingredient satisfies every
inclusion congruence. The same physical embedding serves all occurrences. -/
theorem bundle_divisible [DecidableEq V] (pos : I→Bool) (i : I) (φ : (O ⊕ Vars W I q) ↪ V)
    (U : Finset V) (rank : root∈ordinary q r) (inside : ∀ f∈ordinary q r,
      (block root f).map ((atom root row g i).trans φ) ⊆ U) :
    Divisible U q r (fun t => indicator (familyMap φ (bundle (r:=r) root row g pos i)) t -
      (if pos i then (1:ℤ) else -1) * indicator {((row i).map seed).map φ} t) := by
  classical
  let p := atom root row g i
  have images (F : Finset (Finset (Position q))) : familyMap φ (familyMap p F) = familyMap (p.trans φ) F := by
    unfold familyMap
    rw [Finset.map_map]
    congr 1
    apply Function.Embedding.ext
    intro S
    exact Finset.map_map ..
  have rt : (fixed root).map (p.trans φ) = ((row i).map seed).map φ := by
    rw [←Finset.map_map,←atom_root root row g]
  obtain ⟨negative,positive⟩ := placed_divisible U root rank (p.trans φ) inside
  rw [rt,←images] at negative positive
  cases h : pos i
  · simpa only [bundle,h,gadget,Bool.false_eq_true,if_false,neg_one_mul,sub_neg_eq_add] using negative
  · simpa only [bundle,h,gadget,if_true,one_mul] using positive

theorem family_divisible [DecidableEq V] (idx : Finset I) (pos : I→Bool) (φ : (O ⊕ Vars W I q) ↪ V)
    (U : Finset V) (rank : root∈ordinary q r) (inside : ∀ i∈idx, ∀ f∈ordinary q r,
      (block root f).map ((atom root row g i).trans φ) ⊆ U) :
    Divisible U q r (fun t => indicator (familyMap φ (family (r:=r) root row g idx pos)) t -
      ∑ i∈idx, (if pos i then (1:ℤ) else -1) * indicator {((row i).map seed).map φ} t) := by
  classical
  let G i := familyMap φ (bundle (r:=r) root row g pos i)
  have dis (i) (_ : i∈idx) (j) (_ : j∈idx) (ne : i≠j) : Disjoint (G i) (G j) :=
    (Finset.disjoint_map _).mpr (bundle_disjoint root row g rank pos ne)
  have un : familyMap φ (family (r:=r) root row g idx pos) = idx.biUnion G := by
    ext t
    simp only [familyMap,family,Finset.mem_map,Finset.mem_biUnion,G]
    constructor
    · rintro ⟨b,⟨i,hi,hb⟩,rfl⟩
      exact ⟨i,hi,b,hb,rfl⟩
    · rintro ⟨i,hi,b,hb,rfl⟩
      exact ⟨b,⟨i,hi,hb⟩,rfl⟩
  have eq (t : Finset V) := indicator_union idx G dis t
  intro T within small
  rw [un]
  unfold project
  simp_rw [←eq,←Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  exact Finset.dvd_sum (fun i hi => bundle_divisible root row g pos i φ U rank (inside i hi) T within small)

end DesignThresholds.Template.Copies.Named
