module

public import DesignThresholds.MainTheorem
public import DesignThresholds.PartiteCopyBalance

@[expose] public section

/-! The Appendix A.1 padded-host decomposition also follows directly from
the independently proved partite robust theorem. -/
noncomputable section
namespace DesignThresholds.PartitePadding
open Finset Filter
open scoped Classical Topology
abbrev Face (q n : ℕ) := Finset (Fin q × Fin n)

def extend {q h n : ℕ} (j : (Fin q × Fin h) ↪ (Fin q × Fin n)) (F : Finset (Face q h)) :=
  F.map (mapEmbedding j).toEmbedding

private theorem colors {q h n : ℕ} (j : (Fin q × Fin h) ↪ (Fin q × Fin n))
    (typed : ∀v,(j v).1=v.1) (e : Face q h) : (e.map j).image Prod.fst=e.image Prod.fst := by
  rw [map_eq_image,image_image]
  exact image_congr fun x _=>typed x

private theorem map_rank {q h n r : ℕ} (j : (Fin q × Fin h) ↪ (Fin q × Fin n))
    (typed : ∀v,(j v).1=v.1) (e : Face q h) : e.map j∈partite q n r ↔ e∈partite q h r := by
  simp only [mem_partite,card_map,colors j typed]

private theorem project_indicator {q n r : ℕ} (F : Finset (Face q n)) (legal : F⊆partite q n r)
    (S : Finset (Fin q)) (sr : S∈ordinary q r) (I : Face q n) :
    Robust.projection (fun e=>if e∈F then 1 else 0) S I =
    (F.filter (fun e=>e.image Prod.fst=S ∧ I⊆e)).card := by
  rw [Robust.projection,sum_boole]
  apply congrArg card
  ext e
  simp only [star,mem_filter,mem_ordinary.mp sr]
  exact ⟨fun v=>⟨v.2,v.1.1.2,v.1.2⟩,fun v=>⟨⟨⟨legal v.1,v.2.1⟩,v.2.2⟩,v.1⟩⟩

private theorem preimage_exists {V W : Type*} [DecidableEq V] [DecidableEq W] [Fintype V]
    (j : V↪W) {I : Finset W} (sub : I⊆univ.map j) : ∃L : Finset V,L.map j=I := by
  refine ⟨univ.filter (fun x=>j x∈I),?_⟩
  ext v
  exact ⟨fun hv=>by obtain ⟨x,hx,rfl⟩ := mem_map.mp hv;exact (mem_filter.mp hx).2,fun hv=>by
    obtain ⟨x,_,rfl⟩ := mem_map.mp (sub hv)
    exact mem_map_of_mem _ (mem_filter.mpr ⟨mem_univ _,hv⟩)⟩

theorem extend_balanced {q h n r : ℕ} (j : (Fin q × Fin h) ↪ (Fin q × Fin n))
    (typed : ∀v,(j v).1=v.1) (F : Finset (Face q h)) (legal : F⊆partite q h r)
    (bal : Robust.Balanced q r h (fun e=>if e∈F then 1 else 0)) :
    Robust.Balanced q r n (fun e=>if e∈extend j F then 1 else 0) := by
  have valid : extend j F⊆partite q n r := by
    intro e he
    obtain ⟨row,inF,rfl⟩ := mem_map.mp he
    exact (map_rank j typed row).mpr (legal inF)
  intro i hi I hI S hS T hT left right
  rw [project_indicator _ valid _ hS,project_indicator _ valid _ hT]
  by_cases named : ∃L : Face q h,L.map j=I
  · obtain ⟨L,rfl⟩ := named
    have small := bal i hi L ((map_rank j typed L).mp hI) S hS T hT
      ((colors j typed L) ▸ left) ((colors j typed L) ▸ right)
    rw [project_indicator _ legal _ hS,project_indicator _ legal _ hT] at small
    have step (e : Face q h) : (mapEmbedding j).toEmbedding e=e.map j := rfl
    simpa only [extend,filter_map,Function.comp_def,step,
      colors j typed,map_subset_map,card_map] using small
  · have empty (S : Finset (Fin q)) : ((extend j F).filter (fun e=>e.image Prod.fst=S ∧ I⊆e))=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨mem,_,inc⟩ := mem_filter.mp he
      obtain ⟨row,_,rfl⟩ := mem_map.mp mem
      apply named
      exact preimage_exists j (inc.trans (map_subset_map.mpr (subset_univ row)))
    rw [empty,empty]


theorem fully_old {q h n r : ℕ} (j : (Fin q × Fin h) ↪ (Fin q × Fin n))
    (typed : ∀v,(j v).1=v.1) :
    extend j (partite q h r)=(partite q n r).filter (fun e=>e⊆univ.map j) := by
  ext e
  constructor
  · intro he
    obtain ⟨f,hf,rfl⟩ := mem_map.mp he
    exact mem_filter.mpr ⟨(map_rank j typed f).mpr hf,map_subset_map.mpr (subset_univ _)⟩
  · intro he
    obtain ⟨hf,sub⟩ := mem_filter.mp he
    obtain ⟨L,rfl⟩ := preimage_exists j sub
    exact mem_map_of_mem _ ((map_rank j typed L).mp hf)

private theorem dense_decomposition {q r : ℕ} (hr : 1≤r) (rq : r<q) (M : ℕ) :
    ∀ᶠ n : ℕ in atTop,∀F⊆partite q n r,(partite q n r\F).card≤M →
    Robust.Balanced q r n (fun e=>if e∈F then 1 else 0) →
    ∃B⊆partite q n q,RefinedAbsorption.IsDecomposition q r F B := by
  obtain ⟨ζ,zp,N,robust⟩ := Precover.Partite.partite_robust hr rq (lam:=1) (by decide) 1 1 zero_lt_one zero_lt_one
  filter_upwards [eventually_ge_atTop N,tendsto_natCast_atTop_atTop.eventually_ge_atTop ((M:ℝ)/ζ),
    eventually_ge_atTop (2:ℕ)] with n nN size n2
  intro F legal small balanced
  let O := Robust.complete (partite q n) r
  let m (e : Face q n) := if e∈F then (1:ℕ) else 0
  have full := Robust.complete_instance (partite q n) (Robust.partClasses q n) (q:=q) (lam:=1) (n:=n)
    zp.le hr (by simp) (fun _ _ h=>(mem_partite.mp h).1) Robust.partite_down
  have inst : Robust.Instance (partite q n) (Robust.partClasses q n) q r 1 n ζ O m ∅ := by
    refine {full with bounded := ?_,supported := ?_,sparse := ?_}
    · intro e;dsimp [m];split <;> omega
    · intro e ne
      have he : e∈F := by by_contra h;simp [m,h] at ne
      exact full.supported e (by simp [Robust.fullDemand,legal he])
    · intro I _
      have inc : Robust.defects O (partite q n r) m 1⊆partite q n r\F := by
        intro e he
        obtain ⟨rank,_,bad⟩ := mem_filter.mp he
        exact mem_sdiff.mpr ⟨rank,fun inF=>bad (ite_eq_left inF)⟩
      have bound : degree (Robust.defects O (partite q n r) m 1) I≤ M :=
        (card_le_card ((filter_subset ..).trans inc)).trans small
      exact (Nat.cast_le.mpr bound).trans (((div_le_iff₀ zp).mp size).trans_eq (mul_comm ..))
  have estimate := robust n nN O m ∅ inst balanced
  have positive : 0 < Bernoulli.prob (partite q n q) (rate (q-r) n 1 (r+1+1)) (Robust.Decomposes (partite q n r) ∅ m) := by
    apply lt_of_lt_of_le _ estimate
    have pos : 0<Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1<n))
    linarith only [Real.exp_lt_one_iff.mpr (by linarith : -(1:ℝ)*Real.log n<0)]
  have yes : ∃H⊆partite q n q,Robust.Decomposes (partite q n r) ∅ m H := by
    by_contra! no
    have empty : ((partite q n q).powerset.filter (Robust.Decomposes (partite q n r) ∅ m))=∅ :=
      eq_empty_iff_forall_notMem.mpr (fun H hh=>no H (mem_powerset.mp (mem_filter.mp hh).1) (mem_filter.mp hh).2)
    simp [Bernoulli.prob,empty] at positive
  obtain ⟨_,sub,B,used,count⟩ := yes
  have inQ := used.trans (sdiff_subset.trans sub)
  refine ⟨B,inQ,fun _ he=>(mem_partite.mp (legal he)).1,fun _ hb=>(mem_partite.mp (inQ hb)).1,?_⟩
  intro e rank
  by_cases he : e∈partite q n r
  · exact count e he
  · have out : e∉F := fun h=>he (legal h)
    rw [ite_eq_right out]
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨inB,inc⟩ := mem_filter.mp ht
    have fullT := inQ inB
    exact he (rank ▸ Robust.partite_down t (by rwa [(mem_partite.mp fullT).1]) e inc)


/-- For all sufficiently large common part sizes, any balanced simple piece on
the original labels can be added to, or omitted from, the same padded face
family. Every block in both decompositions is a physical transversal. -/
theorem padded_decompositions {q r : ℕ} (hr : 1≤r) (rq : r<q) (h : ℕ) :
    ∀ᶠ n : ℕ in atTop,∀j : (Fin q × Fin h) ↪ (Fin q × Fin n),(∀v,(j v).1=v.1) →
    ∀J⊆partite q h r,Robust.Balanced q r h (fun e=>if e∈J then 1 else 0) →
    let D := (partite q n r).filter (fun e=>¬e⊆univ.map j)
    ∃ B₀⊆partite q n q,∃B₁⊆partite q n q,
      RefinedAbsorption.IsDecomposition q r D B₀ ∧
      RefinedAbsorption.IsDecomposition q r (D∪extend j J) B₁ := by
  let M := (partite q h r).card
  filter_upwards [dense_decomposition hr rq M] with n decompose
  intro j typed J rank balanced
  let whole := partite q n r
  let old := extend j (partite q h r)
  let add := extend j J
  let D := whole\old
  have idD : (partite q n r).filter (fun e=>¬e⊆univ.map j)=D := by
    dsimp [D,whole,old];rw [fully_old j typed];ext e;simp;tauto
  rw [idD]
  have inside : old⊆whole := by
    dsimp [old];rw [fully_old j typed];exact filter_subset ..
  have incl : add⊆old := map_subset_map.mpr rank
  have gap : (whole\D).card≤M := by
    have sub : whole\D⊆old := by
      intro e he
      by_contra ho
      exact (mem_sdiff.mp he).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp he).1,ho⟩)
    exact (card_le_card sub).trans_eq (card_map ..)
  let G := PartiteLift.balancedGroup q r n
  let row (F : Finset (Face q n)) (e : Face q n) : ℕ := if e∈F then 1 else 0
  let signed (F : Finset (Face q n)) (e : Face q n) : ℤ := row F e
  have full : signed whole∈G := (PartiteLift.z_of_nat _).mpr (Robust.partite_full_balanced q r n 1)
  have past : signed old∈G := (PartiteLift.z_of_nat _).mpr (extend_balanced j typed (partite q h r) Subset.rfl (Robust.partite_full_balanced q r h 1))
  have piece : signed add∈G := (PartiteLift.z_of_nat _).mpr (extend_balanced j typed J rank balanced)
  have fresh : signed D∈G := by
    apply PartiteLift.balanced_congr_rows (G.sub_mem full past)
    intro e he
    change signed whole e-signed old e=signed D e
    by_cases ho : e∈old <;> simp [signed,row,D,whole,he,ho]
  have both : signed (D∪add)∈G := by
    apply PartiteLift.balanced_congr_rows (G.add_mem fresh piece)
    intro e he
    change signed D e+signed add e=signed (D∪add) e
    by_cases used : e∈add
    · have hd : e∉D := fun he=>(mem_sdiff.mp he).2 (incl used)
      simp [signed,row,used,hd]
    · simp [signed,row,used]
  obtain ⟨B₀,legal₀,off⟩ := decompose D sdiff_subset gap ((PartiteLift.z_of_nat _).mp fresh)
  obtain ⟨B₁,legal₁,on⟩ := decompose (D∪add) (union_subset sdiff_subset (incl.trans inside))
    ((card_le_card (sdiff_subset_sdiff Subset.rfl subset_union_left)).trans gap) ((PartiteLift.z_of_nat _).mp both)
  exact ⟨B₀,legal₀,B₁,legal₁,off,on⟩

end DesignThresholds.PartitePadding
