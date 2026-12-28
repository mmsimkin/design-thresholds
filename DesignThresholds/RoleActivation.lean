module

public import DesignThresholds.RolePreparation
public import DesignThresholds.Shared.RoleAssembly

@[expose] public section

/-! Replace labelled roles of a directly placed matching by retained requests,
using a single common service witness for each role. -/
noncomputable section
namespace DesignThresholds.Shared
open Finset
open scoped Classical
variable {I T E V : Type*} [DecidableEq I] [Fintype I] [DecidableEq E] [DecidableEq V]
variable {bd : E→Finset V} {host : Finset E} {H : Finset (I×E)} {N : ℕ} {D ν C : ℝ}

/-- Tags distinguish the selected service roles (some i) from the physically
sampled arms (none). The direct matching is on occurrence identities. -/
theorem Prepared.activate (p : Prepared univ bd host H N D ν C)
    (pins : I→Finset E) (cur : I→Finset (Finset E))
    (state : ∀ i,Pruning.Service ((1/8)/D) (p.family i) (pins i) (cur i))
    (occ : Finset T) (block : T→E) (kind : T→Option I)
    (matched : Matching (fun t => bd (block t)) occ)
    (recorded : ∀ t∈occ,∀ i,kind t=some i → block t∈pins i)
    (apart : Disjoint (univ.biUnion p.K) (covered (fun t => bd (block t)) occ)) :
    let arms := (occ.filter (fun t => kind t=none)).image block
    ∃ T⊆arms∪univ.biUnion (roleSample host H), Matching bd T ∧
      covered bd T=univ.biUnion p.K∪covered (fun t => bd (block t)) occ := by
  intro arms
  let S (i : I) := (occ.filter (fun t => kind t=some i)).image block
  let coveredKind (i : Option I) := covered bd ((occ.filter (fun t => kind t=i)).image block)
  have membership (v : V) (i : Option I) : v∈coveredKind i ↔ ∃ t∈occ,kind t=i ∧ v∈bd (block t) := by
    dsimp only [coveredKind]
    rw [mem_covered]
    constructor
    · rintro ⟨e,he,hv⟩
      obtain ⟨t,ht,rfl⟩ := mem_image.mp he
      exact ⟨t,(mem_filter.mp ht).1,(mem_filter.mp ht).2,hv⟩
    · rintro ⟨t,ht,eq,hv⟩
      exact ⟨_,mem_image_of_mem _ (mem_filter.mpr ⟨ht,eq⟩),hv⟩
  have part (i : Option I) : coveredKind i⊆covered (fun t => bd (block t)) occ := by
    intro v hv
    obtain ⟨t,ht,_,row⟩ := (membership v i).mp hv
    exact (mem_covered _).mpr ⟨t,ht,row⟩
  have separate {i j : Option I} (ne : i≠j) : Disjoint (coveredKind i) (coveredKind j) := by
    apply disjoint_left.mpr
    intro v hi hj
    obtain ⟨t,ht,kt,vt⟩ := (membership v i).mp hi
    obtain ⟨z,hz,kz,vz⟩ := (membership v j).mp hj
    exact ne (kt.symm.trans ((congrArg kind (matched ht hz vt vz)).trans kz))
  have away (i : I) (k : Option I) : Disjoint (p.K i) (coveredKind k) :=
    apart.mono (subset_biUnion_of_mem p.K (mem_univ i)) (part k)
  have included (i : I) : S i⊆pins i := by
    intro e he
    obtain ⟨t,ht,rfl⟩ := mem_image.mp he
    exact recorded t (mem_filter.mp ht).1 i (mem_filter.mp ht).2
  have pack : Matching bd arms := by
    intro e he g hg v ve vg
    obtain ⟨t,ht,rfl⟩ := mem_image.mp he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
    exact congrArg block (matched (mem_filter.mp ht).1 (mem_filter.mp hz).1 ve vg)
  let faces (i : I) := p.K i∪coveredKind (some i)
  have cross (i j : I) (ne : i≠j) : Disjoint (faces i) (faces j) :=
    disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨p.disjoint i (mem_univ _) j (mem_univ _) ne,away ..⟩,
      disjoint_union_right.mpr ⟨(away ..).symm,separate (fun k => ne (Option.some.inj k))⟩⟩
  have armCross : Disjoint (covered bd arms) (univ.biUnion faces) := by
    apply disjoint_left.mpr
    intro v ha hf
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hf
    rcases mem_union.mp hi with kr | tagged
    · exact (disjoint_left.mp (away i none)) kr ha
    · exact (disjoint_left.mp (separate (by simp : (none:Option I)≠some i))) ha tagged
  obtain ⟨_,_,work⟩ := realize_roles bd univ (fun _ => host) (roleSample host H) p.K p.family cur pins
    (fun _=>N) (fun _=>D) (fun _=>ν) (fun _=>C) p.service (fun i _ => state i)
  obtain ⟨T,ret,ok,cv⟩ := work S (fun i _=>included i) (fun i _ j _=>cross i j) arms pack armCross
  refine ⟨T,ret,ok,cv.trans ?_⟩
  change coveredKind none∪univ.biUnion faces=_
  ext v
  constructor
  · intro h
    rcases mem_union.mp h with arm | role
    · exact mem_union_right _ (part none arm)
    · obtain ⟨i,_,h⟩ := mem_biUnion.mp role
      rcases mem_union.mp h with k|r
      · exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,k⟩)
      · exact mem_union_right _ (part _ r)
  · intro h
    rcases mem_union.mp h with k|direct
    · obtain ⟨i,_,h⟩ := mem_biUnion.mp k
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_union_left _ h⟩)
    · obtain ⟨t,ht,row⟩ := (mem_covered _).mp direct
      cases eq : kind t with
      | none => exact mem_union_left _ ((membership v none).mpr ⟨t,ht,eq,row⟩)
      | some i => exact mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,mem_union_right _ ((membership v _).mpr ⟨t,ht,eq,row⟩)⟩)

end DesignThresholds.Shared
