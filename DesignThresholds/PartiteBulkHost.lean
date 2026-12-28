module

public import DesignThresholds.BulkUniformReady
public import DesignThresholds.PartiteWeights
public import DesignThresholds.LowerTail
public import DesignThresholds.ReserveThinning

@[expose] public section

/-! Partite physical hosts and their categorical coordinates. Every
coordinate is a permitted q-block; a zero residual face has no ordinary copy. -/
noncomputable section
open Classical Finset
namespace DesignThresholds.Bulk.Partite
abbrev Copy (q n : ℕ) := Face q n × ℕ

def host {n : ℕ} (q : ℕ) (Z : Finset (Face q n)) := partite q n q \ Z
def bd {n q : ℕ} {Z : Finset (Face q n)} (r : ℕ) (i : host q Z) := i.val.powersetCard r
def U {q n : ℕ} (r : ℕ) (m : Face q n → ℕ) (Y : Finset (Face q n)) := demandCopies (partite q n r) Y m
def designated {q n : ℕ} (m : Face q n → ℕ) (f : Face q n) : Copy q n := (f,m f-1)
def pick {q n : ℕ} (f : Face q n) : Copy q n := (f,0)
def faces {q n : ℕ} (r : ℕ) (m : Face q n → ℕ) (Y : Finset (Face q n)) :=
  (partite q n r).filter fun f => 0 < Fractional.residual m Y f
def blocks {q n : ℕ} (r : ℕ) (m : Face q n → ℕ) (Y Z : Finset (Face q n)) :=
  (host q Z).filter fun B => B.powersetCard r ⊆ faces r m Y

theorem subface {q n k r : ℕ} {B f : Face q n} (rank : B∈partite q n k) (hf : f∈B.powersetCard r) :
    f∈partite q n r := (mem_powersetCard.mp hf).2 ▸ downward rank (mem_powersetCard.mp hf).1

def eligible {n q : ℕ} (r : ℕ) (m : Face q n → ℕ) (Y Z : Finset (Face q n)) (i : host q Z) :=
  i.val ∈ blocks r m Y Z

abbrev Alt {n q : ℕ} (r : ℕ) (m : Face q n → ℕ) (Y Z : Finset (Face q n)) (i : host q Z) :=
  Draw.Action (bd r i) (Draw.fiber (U r m Y) Prod.fst) Prod.fst Y

private theorem count_lift {α : Type*} (H : Finset α) (P : α → Prop) [DecidablePred P] [DecidablePred (fun t : H => P t.val)] :
    (univ.filter (fun t : H => P t.val)).card = (H.filter P).card := by
  classical
  apply Finset.card_bij (fun t _ => t.val)
  · intro t ht; exact mem_filter.mpr ⟨t.property,(mem_filter.mp ht).2⟩
  · intro t _ s _ eq; exact Subtype.ext eq
  · intro s hs
    obtain ⟨sh,ok⟩ := mem_filter.mp hs
    exact ⟨⟨s,sh⟩,mem_filter.mpr ⟨mem_univ _,ok⟩,rfl⟩

theorem live_fiber {q n r : ℕ} (m : Face q n → ℕ) (Y : Finset (Face q n)) {f : Face q n} (fr : f ∈ partite q n r) :
    (Draw.fiber (U r m Y) Prod.fst f).card=Fractional.residual m Y f := demand_fiber _ _ _ fr

theorem projected_positive {q n r : ℕ} (m : Face q n → ℕ) (Y : Finset (Face q n)) :
    (U r m Y).image Prod.fst = faces r m Y := by
  ext f
  constructor
  · intro hf
    obtain ⟨c,cu,rfl⟩ := mem_image.mp hf
    obtain ⟨g,gr,h⟩ := mem_biUnion.mp cu
    obtain ⟨j,hj,eq⟩ := mem_image.mp h
    subst c
    exact mem_filter.mpr ⟨gr,Nat.zero_lt_of_lt (mem_range.mp hj)⟩
  · intro hf
    obtain ⟨fr,pos⟩ := mem_filter.mp hf
    exact mem_image.mpr ⟨(f,0),mem_biUnion.mpr ⟨f,fr,mem_image.mpr ⟨0,mem_range.mpr pos,rfl⟩⟩,rfl⟩

theorem pick_allowed {n q r : ℕ} (m : Face q n → ℕ) (Y Z : Finset (Face q n)) (i : host q Z)
    (ok : eligible r m Y Z i) {f : Face q n} (fi : f∈bd r i) : pick f ∈ U r m Y := by
  have s := (mem_filter.mp ok).2 fi
  obtain ⟨fr,pos⟩ := mem_filter.mp s
  exact mem_biUnion.mpr ⟨f,fr,mem_image.mpr ⟨0,mem_range.mpr pos,rfl⟩⟩

theorem multiplicity {q n r lam : ℕ} (m : Face q n → ℕ) (Y : Finset (Face q n)) (cap : ∀ f,m f≤lam)
    (f : Face q n) : (Draw.fiber (U r m Y) Prod.fst f).card≤lam := by
  by_cases h : f∈partite q n r
  · rw [live_fiber m Y h]; exact (Nat.sub_le ..).trans (cap f)
  · have emp : Draw.fiber (U r m Y) Prod.fst f=∅ := eq_empty_iff_forall_notMem.mpr (by
      intro c hc
      obtain ⟨cu,eq⟩ := mem_filter.mp hc
      have cf := mem_image_of_mem Prod.fst cu
      rw [show (U r m Y).image Prod.fst=faces r m Y from projected_positive ..,eq] at cf
      exact h (mem_filter.mp cf).1)
    simp [emp]

theorem star_bound {n q r : ℕ} (Z : Finset (Face q n)) (e : Face q n) :
    (Product.star (bd (q := q) (Z := Z) r) e).card ≤ n^(q-r) := by
  unfold Product.star bd
  rw [count_lift (host q Z) (fun t => e∈t.powersetCard r)]
  by_cases er : e.card=r
  · have sub : (host q Z).filter (fun t => e∈t.powersetCard r) ⊆ star (partite q n q) e := by
      intro t ht
      obtain ⟨tH,hT⟩ := mem_filter.mp ht
      exact mem_filter.mpr ⟨(mem_sdiff.mp tH).1,(mem_powersetCard.mp hT).1⟩
    have u := card_le_card sub
    rw [card_partite_star,er] at u
    split_ifs at u
    · exact u
    · exact u.trans (Nat.zero_le _)
  · simp [mem_powersetCard,er]

theorem pair_bound {n q r : ℕ} (Z : Finset (Face q n)) {p : Face q n×Face q n}
    (hp : p∈Draw.pairs (partite q n r)) :
    (univ.filter (fun i : host q Z => p.1∈bd r i ∧ p.2∈bd r i)).card ≤ n^(q-r-1) := by
  unfold bd
  rw [count_lift (host q Z) (fun t => p.1∈t.powersetCard r ∧ p.2∈t.powersetCard r)]
  obtain ⟨h,ne⟩ := mem_filter.mp hp
  obtain ⟨a,b⟩ := mem_product.mp h
  apply (card_le_card _).trans (card_partite_codegree_le a b ne)
  intro t ht
  obtain ⟨tt,x,y⟩ := mem_filter.mp ht
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp tt).1,(mem_powersetCard.mp x).1⟩,
    mem_filter.mpr ⟨(mem_sdiff.mp tt).1,(mem_powersetCard.mp y).1⟩⟩

theorem weight_sum {n q r : ℕ} (m : Face q n → ℕ) (Y Z : Finset (Face q n)) (w : Face q n → ℝ)
    (off : ∀ t,t ∉ blocks r m Y Z → w t=0) {e : Face q n} (er : e ∈ partite q n r)
    :
    ∑ i∈Product.star (bd (q := q) (Z := Z) r) e,w i.val = ∑ t∈star (partite q n q) e,w t := by
  rw [Product.star,sum_filter]
  change ∑ i : host q Z, (if e∈i.val.powersetCard r then w i.val else 0) = _
  rw [sum_coe_sort (host q Z) (fun t => if e∈t.powersetCard r then w t else 0)]
  simp only [mem_powersetCard,(mem_partite.mp er).1,and_true]
  rw [← sum_filter]
  apply sum_subset (filter_subset_filter _ sdiff_subset)
  intro t ht nt
  apply off
  intro poss
  exact nt (mem_filter.mpr ⟨(mem_filter.mp poss).1,(mem_filter.mp ht).2⟩)

theorem reserve_count {n q r : ℕ} (Y Z : Finset (Face q n)) (e : Face q n) :
    (univ.filter (fun i : host q Z => e∈bd r i ∧ (bd r i).erase e⊆Y)).card =
      (ReserveThinning.central (host q Z) Y r e).card := by
  exact count_lift (host q Z) (fun t => e∈t.powersetCard r ∧ (t.powersetCard r).erase e⊆Y)

/-- The strong completions are eligible main blocks for every positive root. -/
theorem availability_count {n q r lam : ℕ} (lp : 0<lam) (O : Set (Face q n)) (m : Face q n → ℕ)
    (Y Z : Finset (Face q n)) {e : Face q n} (live : e ∈ faces r m Y) :
    (strongBlocks q r e O m lam Y Z).card ≤
      (univ.filter (fun i : host q Z => eligible r m Y Z i ∧ e∈bd r i)).card := by
  let P (t : Face q n) := t∈blocks r m Y Z ∧ e∈t.powersetCard r
  have eq : univ.filter (fun i : host q Z => eligible r m Y Z i ∧ e∈bd r i) = univ.filter (fun i : host q Z => P i.val) :=
    filter_congr (fun _ _ => Iff.rfl)
  rw [eq,count_lift (host q Z) P]
  apply card_le_card
  intro t ht
  obtain ⟨tq,et,free,full⟩ := mem_filter.mp ht
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨tq,free⟩,mem_filter.mpr ⟨mem_sdiff.mpr ⟨tq,free⟩,?_⟩,
    mem_powersetCard.mpr ⟨et,(mem_partite.mp (mem_filter.mp live).1).1⟩⟩
  intro f hf
  rcases full f hf with eq | ⟨_,same,empty⟩
  · exact eq ▸ live
  · exact mem_filter.mpr ⟨subface tq hf,by simpa [Fractional.residual,same,empty] using lp⟩

end DesignThresholds.Bulk.Partite
