module

public import DesignThresholds.RankOneTemplate
public import DesignThresholds.PartiteGround
public import RefinedAbsorption.Absorber17.Maps

@[expose] public section

/-! Rank-one templates under retirements. Restricting the flexible set
cancels every candidate incident to a retired singleton. A part-preserving
swap moves an exhausted auxiliary vertex and preserves all unhit candidates. -/
noncomputable section
namespace DesignThresholds.RankOne
open Finset RefinedAbsorption Bulk.Partite
open scoped Classical
variable {q n B : ℕ}
abbrev Face (q n : ℕ) := Finset (Vertex q n)

structure Snapshot (q n B : ℕ) (X A P : Finset (Face q n)) : Prop where
  rank : A∪X⊆partite q n 1
  disjoint : Disjoint A X
  candidates : P⊆partite q n q
  support : ∀ Q∈P,Q.powersetCard 1⊆A∪X
  degree : ∀ f∈partite q n 1,DesignThresholds.degree P f≤B
  serve : ∀ L⊆X,Robust.Balanced q 1 n (fun f=>if f∈L then 1 else 0) →
    ∃ T⊆P,IsDecomposition q 1 (A∪L) T

theorem initial_snapshot (q : ℕ) (hq : 0<q) :
    ∃ B : ℕ,∀ η : ℝ,0<η → ∃ ε : ℝ,0<ε ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ X : Finset (Face q n),X⊆partite q n 1 → (degree X ∅:ℝ)≤ε*n →
        ∃ A P : Finset (Face q n),Snapshot q n B X A P ∧ (degree A ∅:ℝ)≤η*n ∧ (degree P ∅:ℝ)≤η*n := by
  obtain ⟨B,init⟩ := partite_rank_one_template q hq
  refine ⟨B,?_⟩
  intro η pos
  obtain ⟨ε,ep,bound⟩ := init η pos
  refine ⟨ε,ep,?_⟩
  filter_upwards [bound] with n ready
  intro X rank cap
  obtain ⟨A,P,legal,disj,aSize,pSize,pRank,support,loads,pack⟩ := ready X rank cap
  exact ⟨A,P,⟨legal,disj,pRank,support,loads,pack⟩,aSize,pSize⟩

namespace Snapshot
variable {X A P : Finset (Face q n)} (d : Snapshot q n B X A P)

def kept (P retired : Finset (Face q n)) := P.filter fun Q=>Disjoint (Q.powersetCard 1) retired

include d in
/-- A surviving packing on A∪L already avoids every retired flexible
singleton, so its physical q-blocks remain available. -/
theorem restrict (retired : Finset (Face q n)) (sub : retired⊆X) :
    Snapshot q n B (X \ retired) A (kept P retired) := by
  refine ⟨(union_subset_union Subset.rfl sdiff_subset).trans d.rank,d.disjoint.mono_right sdiff_subset,
    (filter_subset ..).trans d.candidates,?_,fun f hf=>(degree_mono (filter_subset ..) f).trans (d.degree f hf),?_⟩
  · intro Q hQ f hf
    obtain ⟨inP,away⟩ := mem_filter.mp hQ
    rcases mem_union.mp (d.support Q inP hf) with inA|inX
    · exact mem_union_left _ inA
    · exact mem_union_right _ (mem_sdiff.mpr ⟨inX,disjoint_left.mp away hf⟩)
  · intro L inside bal
    obtain ⟨T,available,ok⟩ := d.serve L (inside.trans sdiff_subset) bal
    refine ⟨T,?_,ok⟩
    intro Q hQ
    refine mem_filter.mpr ⟨available hQ,disjoint_left.mpr ?_⟩
    intro f hf old
    have used := ok.cliqueEdges_subset hQ hf
    rcases mem_union.mp used with inA|inL
    · exact disjoint_left.mp d.disjoint inA (sub old)
    · exact (mem_sdiff.mp (inside inL)).2 old

include d in
theorem restrict_changes (retired : Finset (Face q n)) (sub : retired⊆X) :
    (P \ kept P retired).card≤retired.card*B := by
  have charged : P \ kept P retired⊆retired.biUnion (star P) := by
    intro Q hQ
    obtain ⟨inP,gone⟩ := mem_sdiff.mp hQ
    by_contra nowhere
    apply gone
    change Q∈P.filter _
    refine mem_filter.mpr ⟨inP,disjoint_left.mpr ?_⟩
    intro f hf old
    exact nowhere (mem_biUnion.mpr ⟨f,old,mem_filter.mpr ⟨inP,(mem_powersetCard.mp hf).1⟩⟩)
  exact (card_le_card charged).trans (card_biUnion_le_card_mul retired (star P) B (fun f hf=>d.degree f (d.rank (mem_union_right _ (sub hf)))))

private theorem image_rank (π : Vertex q n ≃ Vertex q n) (part : ∀v,(π v).1=v.1)
    {e : Face q n} {k : ℕ} (he : e∈partite q n k) : e.map π.toEmbedding∈partite q n k := by
  obtain ⟨size,colors⟩ := mem_partite.mp he
  refine mem_partite.mpr ⟨(card_map _).trans size,?_⟩
  have eq : (e.map π.toEmbedding).image Prod.fst=e.image Prod.fst := by
    simp only [map_eq_image,image_image]
    apply image_congr
    exact fun v _=>part v
  rwa [eq]

private theorem image_degree (π : Vertex q n ≃ Vertex q n) (T : Finset (Face q n)) (e : Face q n) :
    DesignThresholds.degree (gmap π.toEmbedding T) (e.map π.toEmbedding)=DesignThresholds.degree T e := by
  unfold DesignThresholds.degree gmap
  rw [filter_map,card_map]
  simp only [Function.comp_def,mapEmb_toEmb_apply,map_subset_map]

include d in
/-- The permutation fixes every currently flexible singleton pointwise,
so exactly the same balanced test L can be fed to the old universal template. -/
theorem relabel (π : Vertex q n ≃ Vertex q n) (part : ∀v,(π v).1=v.1)
    (fixes : ∀f∈X,f.map π.toEmbedding=f) : Snapshot q n B X (gmap π.toEmbedding A) (gmap π.toEmbedding P) := by
  have eq (L : Finset (Face q n)) (sub : L⊆X) : gmap π.toEmbedding L=L := by
    ext f
    constructor
    · rintro hf
      obtain ⟨e,he,rfl⟩ := mem_gmap.mp hf
      rwa [fixes e (sub he)]
    · intro hf
      exact mem_gmap.mpr ⟨f,hf,fixes f (sub hf)⟩
  have all := gmap_union π.toEmbedding A X
  rw [eq X Subset.rfl] at all
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro e he
    obtain ⟨f,hf,rfl⟩ := mem_gmap.mp (all.symm ▸ he)
    exact image_rank π part (d.rank hf)
  · rw [←eq X Subset.rfl]
    exact (disjoint_gmap _).mpr d.disjoint
  · intro e he
    obtain ⟨f,hf,rfl⟩ := mem_gmap.mp he
    exact image_rank π part (d.candidates hf)
  · intro Q hQ
    obtain ⟨e,he,rfl⟩ := mem_gmap.mp hQ
    rw [←all]
    change cliqueEdges 1 (e.map π.toEmbedding)⊆_
    rw [←gmap_cliqueEdges]
    exact gmap_mono _ (d.support e he)
  · intro e he
    let f := e.map π.symm.toEmbedding
    have back : f.map π.toEmbedding=e := by simp [f,map_map]
    rw [←back,image_degree]
    exact d.degree f (image_rank π.symm (fun v=>by simpa using (part (π.symm v)).symm) he)
  · intro L sub bal
    obtain ⟨T,pp,cover⟩ := d.serve L sub bal
    refine ⟨gmap π.toEmbedding T,gmap_mono _ pp,?_⟩
    simpa only [gmap_union,eq L sub] using cover.gmap π.toEmbedding

end Snapshot
end DesignThresholds.RankOne
