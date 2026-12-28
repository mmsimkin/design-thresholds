module

public import DesignThresholds.RankOneRepair

@[expose] public section

/-! Relocate only auxiliary singleton vertices that have become forbidden.
Every changed candidate is charged to a moved vertex through the bounded
singleton incidence of the current template. -/
noncomputable section
namespace DesignThresholds.RankOne.Snapshot
open Finset RefinedAbsorption Bulk.Partite
open scoped Classical
variable {q n B : ℕ} {X A P : Finset (Face q n)}

/-- A part contains n distinct singleton labels. -/
private theorem fresh (i : Fin q) (Z : Finset (Face q n)) (room : Z.card<n) :
    ∃y : Vertex q n,y.1=i ∧ {y}∉Z := by
  let labels := (part n i).image (fun v=>({v} : Face q n))
  have sz : labels.card=n := (card_image_of_injective _ (fun _ _ eq=>singleton_inj.mp eq)).trans (part_card i)
  obtain ⟨_,inside,out⟩ := exists_mem_notMem_of_card_lt_card (room.trans_eq sz.symm)
  obtain ⟨y,hy,rfl⟩ := mem_image.mp inside
  exact ⟨y,mem_part.mp hy,out⟩

private theorem fixed_swap {α : Type*} [DecidableEq α] {x y : α} (G : Finset α)
    (noX : x∉G) (noY : y∉G) : G.map (Equiv.swap x y).toEmbedding=G := by
  apply eq_of_subset_of_card_le _ (by simp)
  intro v hv
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hv
  simpa only [Equiv.coe_toEmbedding,Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hu noX)
    (ne_of_mem_of_not_mem hu noY)] using hu

theorem move (d : Snapshot q n B X A P) (blocked : Finset (Face q n)) {x : Vertex q n}
    (aux : {x}∈A) (room : A.card+X.card+blocked.card<n) :
    ∃ A' P' : Finset (Face q n),Snapshot q n B X A' P' ∧ A'.card=A.card ∧ P'.card=P.card ∧
      A'∩blocked=(A∩blocked).erase {x} ∧ (P' \ P).card≤B ∧ (P \ P').card≤B := by
  have space : (A∪X∪blocked).card<n :=
    ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)).trans_lt room
  obtain ⟨y,same,freshY⟩ := fresh x.1 (A∪X∪blocked) space
  have notOld : {y}∉A∪X := fun hy=>freshY (mem_union_left _ hy)
  have notBad : {y}∉blocked := fun hy=>freshY (mem_union_right _ hy)
  let π := Equiv.swap x y
  have part (v : Vertex q n) : (π v).1=v.1 := by
    by_cases vx : v=x
    · simpa [π,vx] using same
    by_cases vy : v=y
    · simpa [π,vy] using same.symm
    · rw [show π v=v from Equiv.swap_apply_of_ne_of_ne vx vy]
  have fix (f : Face q n) (sing : f.card=1) (nx : f≠{x}) (ny : f≠{y}) : f.map π.toEmbedding=f := by
    obtain ⟨v,rfl⟩ := card_eq_one.mp sing
    exact fixed_swap _ (fun m=>nx (by rw [mem_singleton.mp m])) (fun m=>ny (by rw [mem_singleton.mp m]))
  have xOut : {x}∉X := disjoint_left.mp d.disjoint aux
  have xFix (f) (hf : f∈X) : f.map π.toEmbedding=f := fix f (mem_partite.mp (d.rank (mem_union_right _ hf))).1
    (ne_of_mem_of_not_mem hf xOut) (ne_of_mem_of_not_mem (mem_union_right A hf) notOld)
  have auxImage : gmap π.toEmbedding A = insert {y} (A.erase {x}) := by
    let a := A.erase {x}
    have rest (f) (hf : f∈a) : f.map π.toEmbedding=f :=
      fix _ (mem_partite.mp (d.rank (mem_union_left _ (mem_erase.mp hf).2))).1 (mem_erase.mp hf).1
        (ne_of_mem_of_not_mem (mem_union_left X (mem_erase.mp hf).2) notOld)
    ext f
    constructor
    · rintro hf
      obtain ⟨e,he,rfl⟩ := mem_gmap.mp hf
      by_cases xeq : e={x}
      · simp [xeq,π]
      · have inside : e∈a := mem_erase.mpr ⟨xeq,he⟩
        rw [rest e inside]; exact mem_insert_of_mem inside
    · intro hf
      rcases mem_insert.mp hf with rfl|inside
      · exact mem_gmap.mpr ⟨{x},aux,by simp [π]⟩
      · exact mem_gmap.mpr ⟨f,(mem_erase.mp inside).2,rest f inside⟩
  let newP := gmap π.toEmbedding P
  have loss : P \ newP⊆star P {x} := by
    intro Q hQ
    obtain ⟨alive,gone⟩ := mem_sdiff.mp hQ
    refine mem_filter.mpr ⟨alive,singleton_subset_iff.mpr ?_⟩
    by_contra noX
    have noY : y∉Q := fun mem=>notOld (d.support Q alive (mem_powersetCard.mpr ⟨singleton_subset_iff.mpr mem,card_singleton _⟩))
    exact gone (mem_gmap.mpr ⟨_,alive,fixed_swap Q noX noY⟩)
  have lc : (P \ newP).card≤B := (card_le_card loss).trans (d.degree _ (d.rank (mem_union_left _ aux)))
  have sz : newP.card=P.card := card_map ..
  have dif : (newP \ P).card=(P \ newP).card := by
    rw [card_sdiff,card_sdiff,sz,inter_comm]
  refine ⟨_,newP,d.relabel π part xFix,card_map ..,sz,?_,dif ▸ lc,lc⟩
  rw [auxImage]
  ext f
  simp only [mem_inter,mem_erase,mem_insert]
  constructor
  · rintro ⟨rfl|inside,bad⟩
    · exact (notBad bad).elim
    · exact ⟨inside.1,inside.2,bad⟩
  · rintro ⟨ne,aux',bad⟩
    exact ⟨Or.inr ⟨ne,aux'⟩,bad⟩

/-- A batch can contain arbitrary already-retired or unused labels. Only
its current auxiliary part produces new candidates. -/
theorem evacuate {A P : Finset (Face q n)} (d : Snapshot q n B X A P) (blocked : Finset (Face q n))
    (room : A.card+X.card+blocked.card<n) :
    ∃ A' P' : Finset (Face q n),Snapshot q n B X A' P' ∧ Disjoint A' blocked ∧
      A'.card=A.card ∧ P'.card=P.card ∧ (P' \ P).card≤(A∩blocked).card*B ∧
      (P \ P').card≤(A∩blocked).card*B := by
  by_cases empty : A∩blocked=∅
  · exact ⟨A,P,d,disjoint_iff_inter_eq_empty.mpr empty,rfl,rfl,by simp,by simp⟩
  obtain ⟨e,both⟩ := nonempty_iff_ne_empty.mpr empty
  have aux := (mem_inter.mp both).1
  obtain ⟨x,rfl⟩ := card_eq_one.mp (mem_partite.mp (d.rank (mem_union_left _ aux))).1
  obtain ⟨A₁,P₁,st,szA,szP,less,inCap,outCap⟩ := d.move blocked aux room
  have step : (A₁∩blocked).card+1=(A∩blocked).card := by rw [less,card_erase_add_one both]
  obtain ⟨A',P',next,clean,aEq,pEq,add,drop⟩ := evacuate (A:=A₁) (P:=P₁) st blocked (by simpa only [szA] using room)
  have chain (a b c : Finset (Face q n)) : (a \ c).card≤(a \ b).card+(b \ c).card := by
    apply (card_le_card (t:=(a \ b)∪(b \ c)) _).trans (card_union_le ..)
    intro f hf
    by_cases mid : f∈b
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mid,(mem_sdiff.mp hf).2⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨(mem_sdiff.mp hf).1,mid⟩)
  refine ⟨A',P',next,clean,aEq.trans szA,pEq.trans szP,?_,?_⟩
  · rw [←step,Nat.add_mul,one_mul]
    exact (chain P' P₁ P).trans (Nat.add_le_add add inCap)
  · rw [←step,Nat.add_mul,one_mul,add_comm]
    exact (chain P P₁ P').trans (Nat.add_le_add outCap drop)
termination_by (A∩blocked).card
decreasing_by omega

end DesignThresholds.RankOne.Snapshot
