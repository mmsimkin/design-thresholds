module

public import DesignThresholds.PartiteStrong
public import DesignThresholds.PartiteMaskHost
public import DesignThresholds.MaskSwitch

@[expose] public section

/-! Positive density of full-demand faces within each physical r-type. -/
noncomputable section
namespace DesignThresholds.Mask.Partite
open Finset Bulk.Partite Cascade
open scoped Classical
variable {q r n lam : ℕ} {ζ : ℝ}

def typePool (Q : Finset (Finset (Vertex q n))) (T : Palette q r) := Q.filter fun f=>f.image Prod.fst=T.val

theorem type_card (Q : Finset (Finset (Vertex q n))) (T : Palette q r) (host : Q⊆partite q n r) :
    (typePool Q T).card≤n^r := by
  have rk := mem_ordinary.mp T.property
  have sub := filter_subset_filter (fun f : Finset (Vertex q n)=>f.image Prod.fst=T.val) host
  change typePool Q T ⊆ _ at sub
  have cap := card_le_card sub
  have eq := card_partite_fixed_parts (n:=n) T.val
  rw [rk] at eq
  exact cap.trans_eq eq

theorem many_full {O : Set (Finset (Vertex q n))} {m : Finset (Vertex q n)→ℕ} {Z : Finset (Finset (Vertex q n))}
    (data : Robust.Instance (partite q n) (Robust.partClasses q n) q r lam n ζ O m Z)
    (T : Palette q r) (hr : 0<r) (zp : 0≤ζ) (step : (n:ℝ)/2≤n-r-(2:ℝ)^r*((q+1)*(ζ*n))) :
    (1/2:ℝ)^r*(n:ℝ)^r≤(typePool (Bulk.Partite.full r O m lam) T).card := by
  let recs := records r O m lam
  have empty : Survives recs ∅ := by
    intro S hs sub
    have eq := subset_empty.mp sub
    subst S
    rcases mem_union.mp hs with hole|defect
    · exact (mem_filter.mp hole).2.2.2.1 data.empty_good
    · have sz := (mem_partite.mp (mem_filter.mp defect).1).1
      rw [card_empty] at sz;omega
  let alphabet (i : ↥T.val) := part n i.val
  let pool := Bulk.Extension.prescribed recs ∅ alphabet
  have ts : Fintype.card ↥T.val=r := by rw [Fintype.card_coe,mem_ordinary.mp T.property]
  have raw := Bulk.Extension.prescribed_bound recs ∅ alphabet (fun _=>part_card _) empty
    (by positivity) (by positivity : 0≤(n:ℝ)/2) (records_load data zp) (by simpa only [card_empty,zero_add,ts] using step)
  have many : (1/2:ℝ)^r*(n:ℝ)^r≤pool.card := by
    rw [ts,div_pow] at raw
    dsimp only [pool];simpa only [one_div,inv_pow,div_eq_inv_mul,mul_one] using raw
  let repr (f : ↥T.val→Vertex q n) := univ.image f
  have inType (f) (hf : f∈pool) : repr f∈typePool (Bulk.Partite.full r O m lam) T := by
    obtain ⟨parts,inj,_,clear⟩ := Bulk.Extension.mem_prescribed.mp hf
    have sz : (repr f).card=r := by simp only [repr,card_image_of_injective _ inj,card_univ,ts]
    have im : (repr f).image Prod.fst=T.val := by
      ext j
      constructor
      · intro h
        obtain ⟨_,hi,rfl⟩ := mem_image.mp h
        obtain ⟨i,_,rfl⟩ := mem_image.mp hi
        rw [mem_part.mp (parts i)]; exact i.property
      · intro h
        let i : ↥T.val := ⟨j,h⟩
        exact mem_image.mpr ⟨f i,mem_image_of_mem f (mem_univ i),mem_part.mp (parts i)⟩
    have rank : repr f∈partite q n r := mem_partite.mpr ⟨sz,by rw [im,mem_ordinary.mp T.property]⟩
    refine mem_filter.mpr ⟨full_of_survives data clear ?_ rank,im⟩
    exact subset_union_right
  have one : Set.InjOn repr pool := by
    intro f hf g hg eq
    have pf := (Bulk.Extension.mem_prescribed.mp hf).1
    have pg := (Bulk.Extension.mem_prescribed.mp hg).1
    funext i
    obtain ⟨j,_,same⟩ := mem_image.mp (show f i∈repr g from eq ▸ mem_image_of_mem f (mem_univ i))
    obtain rfl : j=i := Subtype.ext ((mem_part.mp (pg j)).symm.trans ((congrArg Prod.fst same).trans (mem_part.mp (pf i))))
    exact same.symm
  exact many.trans (Nat.cast_le.mpr (card_le_card_of_injOn repr inType one))

end DesignThresholds.Mask.Partite
