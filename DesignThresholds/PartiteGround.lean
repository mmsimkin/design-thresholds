module

public import DesignThresholds.SwitchGround
public import DesignThresholds.PartiteLift
public import DesignThresholds.PartiteStars

@[expose] public section

/-! Transversal grounds for strong extensions and switch placements. -/
noncomputable section
namespace DesignThresholds.Bulk.Partite
open Finset Cascade
open scoped Classical
variable {q r n lam : ℕ} {ζ : ℝ}
abbrev Vertex (q n : ℕ) := Fin q × Fin n
variable {O : Set (Finset (Vertex q n))} {m : Finset (Vertex q n)→ℕ} {Z : Finset (Finset (Vertex q n))}

def part (n : ℕ) (i : Fin q) : Finset (Vertex q n) :=
  univ.map ⟨Prod.mk i,fun _ _ eq=>congrArg Prod.snd eq⟩

@[simp] theorem mem_part {i : Fin q} {v : Vertex q n} : v∈part n i ↔ v.1=i := by
  rcases v with ⟨j,u⟩
  constructor
  · intro h
    obtain ⟨x,_,e⟩ := mem_map.mp h
    exact congrArg Prod.fst e.symm
  · intro h
    exact mem_map.mpr ⟨u,mem_univ _,by subst i; rfl⟩

@[simp] theorem part_card (i : Fin q) : (part n i).card=n := by simp [part]

theorem part_member (i : Fin q) : part n i ∈ Robust.partClasses q n := by
  apply mem_image.mpr ⟨i,mem_univ _,?_⟩
  ext v; simp

theorem downward {B f : Finset (Vertex q n)} {k : ℕ} (hb : B∈partite q n k) (sub : f⊆B) :
    f∈partite q n f.card :=
  mem_partite.mpr ⟨rfl,card_image_of_injOn ((injOn_of_card_image_eq ((mem_partite.mp hb).2.trans (mem_partite.mp hb).1.symm)).mono sub)⟩

def full (r : ℕ) (O : Set (Finset (Vertex q n))) (m : Finset (Vertex q n)→ℕ) (lam : ℕ) :=
  (partite q n r).filter fun e => Robust.GoodFace O e ∧ m e=lam

def records (r : ℕ) (O : Set (Finset (Vertex q n))) (m : Finset (Vertex q n)→ℕ) (lam : ℕ) :=
  initialHoles (partite q n) O r ∪ Robust.defects O (partite q n r) m lam

theorem holes_load (data : Robust.Instance (partite q n) (Robust.partClasses q n) q r lam n ζ O m Z)
    (hz : 0≤ζ) (T : Finset (Vertex q n)) :
    extensionLoad (initialHoles (partite q n) O r) T≤q*(ζ*n) := by
  have low := initial_hole_load data (fun v=>⟨part n v.1,part_member _,mem_part.mpr rfl⟩) hz T
  have card : (Robust.partClasses q n).card≤q := by simpa [Robust.partClasses] using
    (card_image_le (s:=(univ : Finset (Fin q))) (f:=fun i=>univ.filter (fun x : Vertex q n =>x.1=i)))
  exact low.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card) (by positivity))

theorem top_load {X : Finset (Finset (Vertex q n))} (rank : X⊆partite q n r) {t : ℝ} (nn : 0≤t)
    (cap : ∀T∈partite q n (r-1),(degree X T:ℝ)≤t) (T : Finset (Vertex q n)) :
    extensionLoad X T≤t := by
  let inc := X.filter fun S=>S.card=T.card+1 ∧ T⊆S
  by_cases h : inc.Nonempty
  · obtain ⟨B,yes⟩ := h
    obtain ⟨hb,sz,sub⟩ := mem_filter.mp yes
    have br := (mem_partite.mp (rank hb)).1
    have legal : T∈partite q n (r-1) := (show T.card=r-1 by omega) ▸ downward (rank hb) sub
    exact (Nat.cast_le.mpr (card_le_card (show inc⊆X.filter (T⊆·) from fun _ hi=>
      mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.2⟩))).trans (cap T legal)
  · change (inc.card:ℝ)≤_
    simpa [not_nonempty_iff_eq_empty.mp h] using nn

theorem union_load {V : Type*} [DecidableEq V] (L H : Finset (Finset V)) (T : Finset V) :
    extensionLoad (L∪H) T≤extensionLoad L T+extensionLoad H T := by
  unfold extensionLoad
  rw [filter_union]
  exact_mod_cast card_union_le ..

theorem records_load (data : Robust.Instance (partite q n) (Robust.partClasses q n) q r lam n ζ O m Z)
    (hz : 0≤ζ) (T : Finset (Vertex q n)) : extensionLoad (records r O m lam) T≤(q+1)*(ζ*n) := by
  have lo := holes_load data hz T
  have hi := top_load (X:=Robust.defects O (partite q n r) m lam) (filter_subset ..) (by positivity) data.sparse T
  exact (union_load _ _ T).trans (by linarith only [lo,hi])

theorem full_of_survives (data : Robust.Instance (partite q n) (Robust.partClasses q n) q r lam n ζ O m Z)
    {Q f : Finset (Vertex q n)} (live : Survives (records r O m lam) Q) (sub : f⊆Q) (rank : f∈partite q n r) :
    f∈full r O m lam := by
  have good : Robust.GoodFace O f := by
    intro S hs
    exact (initial_survives data.downward ((card_lt_card hs).trans_eq (mem_partite.mp rank).1)
      (fun _ ht => downward rank (ht.trans hs.subset))).mp (fun B hb bs=>live B (mem_union_left _ hb) (bs.trans (hs.subset.trans sub)))
  refine mem_filter.mpr ⟨rank,good,?_⟩
  by_contra bad
  exact live f (mem_union_right _ (mem_filter.mpr ⟨rank,good,bad⟩)) sub

theorem survives_of_full {Q : Finset (Vertex q n)} (rq : r≤Q.card)
    (ok : Q.powersetCard r⊆full r O m lam) : Survives (records r O m lam) Q := by
  intro S hs sub
  rcases mem_union.mp hs with low|high
  · obtain ⟨lt,_,bad,_⟩ := (mem_filter.mp low).2
    obtain ⟨f,sf,top,sz⟩ := exists_subsuperset_card_eq sub lt.le rq
    have good := (mem_filter.mp (ok (mem_powersetCard.mpr ⟨top,sz⟩))).2.1
    exact bad (good S (Finset.ssubset_iff_subset_ne.mpr ⟨sf,fun eq=>by subst f; omega⟩))
  · obtain ⟨rank,_,bad⟩ := mem_filter.mp high
    have sz := (mem_partite.mp rank).1
    exact bad (mem_filter.mp (ok (mem_powersetCard.mpr ⟨sub,sz⟩))).2.2

theorem typed_full {B : Finset (Vertex q n)} (rank : B∈partite q n q) : PartiteLift.Typed univ B := by
  obtain ⟨bc,ic⟩ := mem_partite.mp rank
  exact ⟨eq_univ_of_card _ (by simpa using ic),injOn_of_card_image_eq (ic.trans bc.symm)⟩

/-- A fixed containing r-type suffices for the lower-star estimate. Hence the
loss from prohibited q-blocks has coefficient one even below rank r. -/
theorem lower_forbidden_degree (rq : r≤q) (rank : Z⊆partite q n q) (hz : 0≤ζ)
    (bound : ∀ f∈partite q n r,(degree Z f:ℝ)≤ζ*(n:ℝ)^(q-r)) (I : Finset (Vertex q n)) (sz : I.card≤r) :
    (degree Z I:ℝ)≤ζ*(n:ℝ)^(q-I.card) := by
  by_cases has : (star Z I).Nonempty
  · obtain ⟨B,hB⟩ := has
    obtain ⟨hb,inc⟩ := mem_filter.mp hB
    have inj := (typed_full (rank hb)).2.mono inc
    have parts := card_image_of_injOn inj
    obtain ⟨J,inJ,_,jr⟩ := exists_subsuperset_card_eq (subset_univ (I.image Prod.fst)) (parts.trans_le sz)
      (by simpa using rq : r≤(univ : Finset (Fin q)).card)
    let rows := star ((partite q n J.card).filter (fun f=>f.image Prod.fst=J)) I
    have card : rows.card=n^(r-I.card) := (card_partite_star_fixed_parts J I inJ inj).trans (by rw [jr])
    have sub : star Z I⊆rows.biUnion (star Z) := by
      intro t ht
      obtain ⟨zt,it⟩ := mem_filter.mp ht
      let f := PartiteLift.restrict J t
      have typed : PartiteLift.Typed J f := PartiteLift.typed_restrict (subset_univ _) (typed_full (rank zt))
      have im := card_image_of_injOn typed.2
      rw [typed.1] at im
      have inrow : f∈rows := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_partite.mpr ⟨im.symm,by rw [typed.1]⟩,typed.1⟩,
        fun x hx=>mem_filter.mpr ⟨it hx,inJ (mem_image_of_mem Prod.fst hx)⟩⟩
      exact mem_biUnion.mpr ⟨f,inrow,mem_filter.mpr ⟨zt,filter_subset ..⟩⟩
    calc
      (degree Z I:ℝ) ≤ ∑ f∈rows,(degree Z f:ℝ) := by exact_mod_cast (card_le_card sub).trans card_biUnion_le
      _ ≤ ∑ _f∈rows,ζ*(n:ℝ)^(q-r) := sum_le_sum (fun f hf=>bound f (jr ▸ (mem_filter.mp (mem_filter.mp hf).1).1))
      _ = _ := by
        simp only [sum_const,nsmul_eq_mul,card,Nat.cast_pow]
        rw [mul_left_comm,←pow_add,show r-I.card+(q-r)=q-I.card by omega]
  · change ((star Z I).card:ℝ)≤_
    rw [not_nonempty_iff_eq_empty.mp has]
    simp; positivity

end DesignThresholds.Bulk.Partite
