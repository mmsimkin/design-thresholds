module

public import DesignThresholds.PartiteCopyRefill

@[expose] public section

/-! A physical two-state absorber at one candidate, with its saved
dependencies and the old-subset charge used during repeated repairs. -/
noncomputable section
namespace DesignThresholds.PartiteLift
open Finset Replacement RefinedAbsorption Template.Copies Template.Signed PartiteAbsorber
open scoped Classical
variable {q h n b : ℕ}

structure AbsData (q n : ℕ) where
  extra : Finset (Physical q n)
  off : Finset (Physical q n)
  on : Finset (Physical q n)
  fresh : Physical q n

structure AbsValid (h b : ℕ) (G : Set (Physical q n)) (ban J : Finset (Physical q n)) (d : AbsData q n) : Prop where
  rank : d.extra⊆partite q n (h+1)
  blocks : d.off∪d.on⊆partite q n q
  inactive : IsDecomposition q (h+1) d.extra d.off
  active : IsDecomposition q (h+1) (J∪d.extra) d.on
  size : d.extra.card≤b ∧ d.off.card≤b ∧ d.on.card≤b
  disjoint : Disjoint d.extra J
  safe : ∀e∈d.extra,Robust.GoodFace G e ∧ e∉ban
  parent : ∀e∈d.extra,∃u∈J,e\d.fresh⊆u

theorem make_absorber {E : Type*} [DecidableEq E] (J : Finset (Physical q n)) (O : Physical q n) {N : ℕ}
    (c : ColoredRooted O J (h+1) N b) (pool : J⊆O.powersetCard (h+1))
    (G : Set (Physical q n)) (face : E→Physical q n) (W : Finset E) (forbidden : Finset (Physical q n))
    {labels n₀ : ℕ} {L : ℕ→ℝ} {C a ε δ δ₀ ε₀ : ℝ}
    (cal : PlacementCalibration (h+1) (b*2^(h+1)) labels b C a L δ₀ ε₀ n₀)
    (rq : h+1<q) (hn : n₀≤n) (ep : 0<ε) (small : ε≤ε₀) (dp : δ≤δ₀) (ap : 0≤a) (space : O.card+N≤labels)
    (host : LowerHost q (h+1) n δ G) (clean : ∀e∈J,Robust.GoodFace G e)
    (ban : ∀T∈G,T.card=h → (degree forbidden T:ℝ)≤(δ+a*ε)*n) (sizes : ∀e∈W,(face e).card=h+1)
    (load : ∀T : Physical q n,T.card≤h → ((through face W T).card:ℝ)≤L T.card*ε*(n:ℝ)^(h+1-T.card)) :
    ∃d : AbsData q n,AbsValid h b G forbidden J d ∧ Disjoint O d.fresh ∧
      (∀e∈d.extra,e∉W.image face) ∧ ∀e∈d.extra,∀T⊆e,T.card≤h → ¬T⊆O →
        ((through face W T).card:ℝ)<L T.card*ε*(n:ℝ)^(h+1-T.card)/2 := by
  obtain ⟨σ,part,inj,fresh,_,pass⟩ := c.sparse_place G forbidden face W cal rq hn ep small dp ap space pool host.legal clean
    (fun T ht size=>host.missing T ht (by omega)) ban sizes load
  obtain ⟨X,Y₀,Y₁,rank,block,off,on,actual,cost,b₀,b₁,owners,apart⟩ := c.realize pool σ inj fresh part
  let F := univ.image σ
  have sep : Disjoint O F := disjoint_left.mpr (fun _ old hf=>by obtain ⟨j,_,rfl⟩ := mem_image.mp hf; exact fresh j old)
  have bans (e) (he:e∈X) : e∉forbidden ∧ e∉W.image face := by
    have size := (mem_partite.mp (rank he)).1
    obtain ⟨t,ht,eq⟩ := mem_image.mp (actual ▸ he)
    subst e
    exact (pass t ht _ Subset.rfl).2 (by omega)
  refine ⟨⟨X,Y₀,Y₁,F⟩,⟨rank,block,off,on,⟨cost,b₀,b₁⟩,apart,?_,?_⟩,sep,(fun e he=>(bans e he).2),?_⟩
  · intro e he
    refine ⟨fun T inc=>?_,(bans e he).1⟩
    have sz := (mem_partite.mp (rank he)).1
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (actual ▸ he)
    exact ((pass t ht T inc.subset).1 (by have := card_lt_card inc;omega)).1
  · intro e he
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (actual ▸ he)
    obtain ⟨u,hu,sub⟩ := (c.pattern_rows ht).2.2.2
    refine ⟨u,hu,?_⟩
    intro x hx
    obtain ⟨inE,no⟩ := mem_sdiff.mp hx
    rcases mem_union.mp inE with old|new
    · exact sub old
    · obtain ⟨i,_,rfl⟩ := mem_image.mp new
      exact (no (mem_image_of_mem σ (mem_univ i))).elim
  · intro e he
    obtain ⟨t,ht,rfl⟩ := mem_image.mp (actual ▸ he)
    exact fun T sub small new=>((pass t ht T sub).1 small).2 (fun fixed=>new (fixed.trans (c.pattern_rows ht).2.2.1))

theorem AbsValid.charge {G : Set (Physical q n)} {ban J : Finset (Physical q n)} {d : AbsData q n}
    (v : AbsValid h b G ban J d) (C : Physical q n) :
    signedOldDegree univ d.fresh (h+1) (indicator d.extra) C≤degree J C*b := by
  let old := signedOldDegree univ d.fresh (h+1) (indicator d.extra) C
  by_cases empty : old=0
  · exact empty.le.trans (Nat.zero_le _)
  obtain ⟨e,he,nz⟩ := exists_ne_zero_of_sum_ne_zero (show (∑e∈(univ.powersetCard (h+1)).filter (fun t=>C⊆t\d.fresh),(indicator d.extra e).natAbs)≠0 from empty)
  have mem : e∈d.extra := by by_contra no; simp [indicator,no] at nz
  obtain ⟨u,hu,owner⟩ := v.parent e mem
  have one : 1≤degree J C := card_pos.mpr ⟨u,mem_filter.mpr ⟨hu,(mem_filter.mp he).2.trans owner⟩⟩
  have bound : old≤Template.Signed.mass univ (h+1) (indicator d.extra) := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros;omega)
  exact (bound.trans (family_mass _ v.rank).le).trans (v.size.1.trans (Nat.le_mul_of_pos_left _ one))

end DesignThresholds.PartiteLift
