module

public import DesignThresholds.PartiteGround
public import DesignThresholds.PartiteExtensions

@[expose] public section

/-! Strong transversal block extensions, retaining the leading coefficient one. -/
noncomputable section
namespace DesignThresholds.Bulk.Partite
open Finset Cascade
open scoped Classical
variable {q r n lam : ℕ} {ζ : ℝ}
variable {O : Set (Finset (Vertex q n))} {m : Finset (Vertex q n)→ℕ} {Y Z : Finset (Finset (Vertex q n))}

/-- A prescribed part is filled just once. The complete resulting block recovers
each of its added vertices from its part. -/
theorem block_count (records : Finset (Finset (Vertex q n))) {e : Finset (Vertex q n)} (rank : e∈partite q n r)
    (live : Survives records e) {b M : ℝ} (bp : 0≤b) (mp : 0≤M) (load : ∀ T,extensionLoad records T≤b)
    (step : M≤n-q-(2:ℝ)^q*b) :
    M^(q-r)≤(((partite q n q).filter (fun B=>e⊆B ∧ Survives records B)).card:ℝ) := by
  let J := univ \ e.image Prod.fst
  have sz : J.card=q-r := by simp [J,card_sdiff_of_subset (subset_univ _),(mem_partite.mp rank).2]
  have rq : r≤q := by simpa only [←(mem_partite.mp rank).2,Fintype.card_fin] using card_le_univ (e.image Prod.fst)
  have add : e.card+Fintype.card ↥J=q := by rw [(mem_partite.mp rank).1,Fintype.card_coe,sz]; omega
  let alph (i : ↥J) := part n i.val
  let pool := Extension.prescribed records e alph
  have bound : M^J.card≤(pool.card:ℝ) := by
    rw [←Fintype.card_coe]
    apply Extension.prescribed_bound records e alph (fun _=>part_card _) live bp mp load
    rw [add]; exact step
  let B (f : ↥J→Vertex q n) := e∪univ.image f
  have legal (f : ↥J→Vertex q n) (hf : f∈pool) : B f∈partite q n q := by
    obtain ⟨parts,inj,off,_⟩ := Extension.mem_prescribed.mp hf
    have dis : Disjoint e (univ.image f) := by
      apply disjoint_left.mpr
      rintro _ he hh
      obtain ⟨i,_,rfl⟩ := mem_image.mp hh
      exact off i he
    have types : (univ.image f).image Prod.fst=J := by
      ext j
      constructor
      · intro h
        obtain ⟨_,hv,rfl⟩ := mem_image.mp h
        obtain ⟨i,_,rfl⟩ := mem_image.mp hv
        rw [mem_part.mp (parts i)]; exact i.property
      · intro hj
        let i : ↥J := ⟨j,hj⟩
        exact mem_image.mpr ⟨f i,mem_image_of_mem f (mem_univ i),mem_part.mp (parts i)⟩
    refine mem_partite.mpr ⟨?_,?_⟩
    · dsimp only [B]; rw [card_union_of_disjoint dis,card_image_of_injective _ inj,card_univ,add]
    · dsimp only [B]; rw [image_union,types,show e.image Prod.fst∪J=univ by simp [J],card_univ,Fintype.card_fin]
  have one : Set.InjOn B pool := by
    intro f hf g hg eq
    have pf := (Extension.mem_prescribed.mp hf).1
    obtain ⟨pg,_,_,_⟩ := Extension.mem_prescribed.mp hg
    funext i
    have mem : f i∈B g := eq ▸ mem_union_right _ (mem_image_of_mem f (mem_univ i))
    rcases mem_union.mp mem with old|newer
    · exact False.elim ((mem_sdiff.mp i.property).2 ((mem_part.mp (pf i)) ▸ mem_image_of_mem Prod.fst old))
    · obtain ⟨j,_,same⟩ := mem_image.mp newer
      obtain rfl : j=i := Subtype.ext ((mem_part.mp (pg j)).symm.trans ((congrArg Prod.fst same).trans (mem_part.mp (pf i))))
      exact same.symm
  rw [sz] at bound
  apply bound.trans (Nat.cast_le.mpr (card_le_card_of_injOn B ?_ one))
  intro f hf
  exact mem_filter.mpr ⟨legal f hf,subset_union_left,(Extension.mem_prescribed.mp hf).2.2.2⟩

def strongBlocks (q r : ℕ) {n : ℕ} (e : Finset (Vertex q n)) (O : Set (Finset (Vertex q n)))
    (m : Finset (Vertex q n)→ℕ) (lam : ℕ) (Y Z : Finset (Finset (Vertex q n))) :=
  (partite q n q).filter fun B=>e⊆B ∧ B∉Z ∧ ∀f∈B.powersetCard r, f=e ∨ Robust.GoodFace O f ∧ m f=lam ∧ f∉Y

/-- An arbitrary good original root need not itself be full or clear of Y.
The other tested faces are all good, full, and outside that reserve, and the
whole transversal block avoids the forbidden physical block family Z. -/
theorem strong_blocks (data : Robust.Instance (partite q n) (Robust.partClasses q n) q r lam n ζ O m Z)
    (hz : 0≤ζ) (yRank : Y⊆partite q n r) (sparse : ∀ S∈partite q n (r-1),(degree Y S:ℝ)≤ζ*n)
    {e : Finset (Vertex q n)} (rank : e∈partite q n r) (root : Robust.GoodFace O e) {M : ℝ} (mp : 0≤M)
    (step : M≤n-q-(2:ℝ)^q*((q+2)*(ζ*n))) :
    M^(q-r)-ζ*(n:ℝ)^(q-r)≤(strongBlocks q r e O m lam Y Z).card := by
  let low := initialHoles (partite q n) O r
  let bad := Robust.defects O (partite q n r) m lam
  let top := (bad∪Y).erase e
  let recs := low∪top
  have sz := (mem_partite.mp rank).1
  have legal (f) (hf : f∈top) : f∈partite q n r := by
    rcases mem_union.mp (mem_erase.mp hf).2 with a|a
    · exact (mem_filter.mp a).1
    · exact yRank a
  have live : Survives recs e := by
    intro f hf inc
    rcases mem_union.mp hf with lo|hi
    · obtain ⟨small,_,missing,_⟩ := (mem_filter.mp lo).2
      exact missing (root f (Finset.ssubset_iff_subset_ne.mpr ⟨inc,fun eq=>by subst f;omega⟩))
    · exact (mem_erase.mp hi).1 (eq_of_subset_of_card_le inc (by rw [sz,(mem_partite.mp (legal _ hi)).1]))
  have lowCap := holes_load data hz
  have cost : ∀ S,extensionLoad recs S≤(q+2)*(ζ*n) := by
    intro S
    have sparseTop (T) (ht : T∈partite q n (r-1)) : (degree top T:ℝ)≤2*(ζ*n) := by
      have inc := degree_mono (erase_subset (a:=e) (s:=bad∪Y)) T
      have cap : degree (bad∪Y) T≤degree bad T+degree Y T := by unfold degree;rw [filter_union];exact card_union_le ..
      have sum := Nat.cast_le (α:=ℝ).mpr (inc.trans cap)
      push_cast at sum
      have left : (degree bad T:ℝ)≤ζ*n := data.sparse T ht
      linarith only [sum,left,sparse T ht]
    exact (union_load low top S).trans (by linarith only [lowCap S,top_load legal (by positivity) sparseTop S])
  let clean := (partite q n q).filter (fun B=>e⊆B ∧ Survives recs B)
  have supply : M^(q-r)≤(clean.card:ℝ) := block_count recs rank live (by positivity) mp cost step
  have sub : clean⊆strongBlocks q r e O m lam Y Z ∪ star Z e := by
    intro B hb
    obtain ⟨legalB,inc,clear⟩ := mem_filter.mp hb
    by_cases banned : B∈Z
    · exact mem_union_right _ (mem_filter.mpr ⟨banned,inc⟩)
    refine mem_union_left _ (mem_filter.mpr ⟨legalB,inc,banned,?_⟩)
    intro f hf
    obtain ⟨inB,fr⟩ := mem_powersetCard.mp hf
    by_cases same : f=e
    · exact Or.inl same
    have fg : Robust.GoodFace O f := by
      intro S ss
      exact (initial_survives data.downward ((card_lt_card ss).trans_eq fr)
        (fun T ht => downward legalB (ht.trans (ss.subset.trans inB)))).mp
        (fun T ht part => clear T (mem_union_left _ ht) (part.trans (ss.subset.trans inB)))
    have goodF : f∉bad∪Y := fun hit=>clear f (mem_union_right _ (mem_erase.mpr ⟨same,hit⟩)) inB
    exact Or.inr ⟨fg,by
      by_contra exc
      exact goodF (mem_union_left _ (mem_filter.mpr ⟨fr ▸ downward legalB inB,fg,exc⟩)),
      fun hy=>goodF (mem_union_right _ hy)⟩
  have cap : clean.card≤(strongBlocks q r e O m lam Y Z).card+degree Z e := (card_le_card sub).trans (card_union_le ..)
  have sum := Nat.cast_le (α:=ℝ).mpr cap
  push_cast at sum
  linarith only [sum,supply,data.forbidden_degree e rank]

/-- Near-full strong extension degree, with ζ and the minimum order chosen
before the root, the starting complex, the reserve, and the forbidden blocks. -/
theorem uniform_strong_blocks (q r : ℕ) {ε : ℝ} (ep : 0<ε) :
    ∃ ζ₀ > (0:ℝ),∃ N : ℕ,∀ n≥N,∀ ζ : ℝ,0≤ζ → ζ≤ζ₀ →
    ∀ (lam : ℕ) (O : Set (Finset (Vertex q n))) (m : Finset (Vertex q n)→ℕ) (Y Z : Finset (Finset (Vertex q n))),
    Robust.Instance (partite q n) (Robust.partClasses q n) q r lam n ζ O m Z →
    Y⊆partite q n r → (∀ S∈partite q n (r-1),(degree Y S:ℝ)≤ζ*n) →
    ∀e∈partite q n r,Robust.GoodFace O e → (1-ε)*(n:ℝ)^(q-r)≤(strongBlocks q r e O m lam Y Z).card := by
  let s := q-r
  let η := min (1/2:ℝ) (ε/(2*((s:ℝ)+1)))
  have ηp : 0<η := lt_min (by norm_num) (by positivity)
  have small : η≤1/2 := min_le_left ..
  have pay : η*(2*((s:ℝ)+1))≤ε := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  let L := (2:ℝ)^q*(q+2)
  have lp : 0<L := by dsimp [L]; positivity
  let ζ₀ := min (η/(2*L)) (ε/2)
  obtain ⟨N,hN⟩ := exists_nat_ge (2*(q:ℝ)/η)
  refine ⟨ζ₀,lt_min (by positivity) (half_pos ep),N,?_⟩
  intro n hn ζ zp zs lam O m Y Z data ranks cap e er good
  have large := (div_le_iff₀ ηp).mp (hN.trans (Nat.cast_le.mpr hn))
  have zpay : ζ*(2*L)≤η := (le_div_iff₀ (by positivity)).mp (zs.trans (min_le_left ..))
  have zhalf : ζ≤ε/2 := zs.trans (min_le_right ..)
  have step : (1-η)*n≤n-q-(2:ℝ)^q*((q+2)*(ζ*n)) := by
    have x := mul_le_mul_of_nonneg_right zpay (Nat.cast_nonneg n (α:=ℝ))
    dsimp only [L] at x
    nlinarith only [large,x]
  apply le_trans _ (strong_blocks data zp ranks cap er good
    (mul_nonneg (by linarith only [small] : 0≤1-η) (Nat.cast_nonneg n)) step)
  rw [mul_pow,←sub_mul]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (Nat.cast_nonneg n) _)
  have bern := one_add_mul_le_pow (a:= -η) (by linarith only [small] : -2≤ -η) s
  rw [←sub_eq_add_neg] at bern
  change 1-ε≤(1-η)^s-ζ
  linarith only [bern,zhalf,pay,ηp]

end DesignThresholds.Bulk.Partite
