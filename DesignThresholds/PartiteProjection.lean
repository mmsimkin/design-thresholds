module

public import DesignThresholds.PartiteExchange
public import DesignThresholds.Switch
public import DesignThresholds.BalancedReserve
public import DesignThresholds.BulkGadgets

@[expose] public section

/-! Physical restricted-word marginals, including the exact denominator of a
ridge projection and the error in the residual demand after thinning. -/
noncomputable section
namespace DesignThresholds.Bulk.Partite
open Finset Switch
open scoped Classical
variable {q n r : ℕ}

def typedPool (J : Finset (Fin q)) (e : Finset (Fin q×Fin n)) :=
  star ((partite q n J.card).filter (fun t=>t.image Prod.fst=J)) e

theorem graph_eq_iff (I : Finset (Fin q)) (x y : Fin q→Fin n) :
    graph I x=graph I y ↔ ∀i∈I, x i=y i := by
  constructor
  · intro eq i hi
    exact (mem_graph.mp (eq ▸ mem_graph.mpr ⟨hi,(rfl : x i=x i)⟩)).2.symm
  · intro same; ext ⟨i,a⟩; simp only [mem_graph]
    by_cases hi : i∈I <;> simp [hi,same]

theorem graph_legal (I : Finset (Fin q)) (x : Fin q→Fin n) : graph I x∈partite q n I.card :=
  mem_partite.mpr ⟨graph_card ..,by rw [graph_parts]⟩

theorem graph_sub {I J : Finset (Fin q)} (sub : I⊆J) (x : Fin q→Fin n) : graph I x⊆graph J x := by
  rintro ⟨i,a⟩ hv;obtain ⟨hi,eq⟩ := mem_graph.mp hv;exact mem_graph.mpr ⟨sub hi,eq⟩

private theorem pin_count (S : Finset (Fin q)) (z : Fin q→Fin n) :
    (univ.filter (fun y : Fin q→Fin n=>∀i∈S,y i=z i)).card=n^(q-S.card) := by
  let alphabet (i : Fin q) : Finset (Fin n) := if i∈S then {z i} else univ
  have eq : univ.filter (fun y : Fin q→Fin n=>∀i∈S,y i=z i)=Fintype.piFinset alphabet := by
    ext y
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
    constructor
    · intro ok i;by_cases hi : i∈S <;> simp [alphabet,hi,ok]
    · intro ok i hi;simpa [alphabet,hi] using ok i
  rw [eq,Fintype.card_piFinset]
  have card (i : Fin q) : (alphabet i).card= if i∈S then 1 else n := by by_cases hi : i∈S <;> simp [alphabet,hi]
  simp only [card,prod_ite,prod_const_one,one_mul,prod_const]
  congr 1
  have filt : univ.filter (fun i : Fin q=>i∉S)=univ \ S := by ext;simp
  rw [filt,card_sdiff_of_subset (subset_univ _),card_fin]

/-- Every possible extension of the fixed assignment on I to J has the same
number of full-word representatives. The resulting marginal is the ordinary
unweighted sum on physical J-extensions divided by n^(|J|−|I|). -/
theorem project_physical [NeZero n] {I J : Finset (Fin q)} (sub : I⊆J) (w : Finset (Fin q×Fin n)→ℝ) (x : Fin q→Fin n) :
    project I (fun z=>w (graph J z)) x =
      (∑e∈typedPool J (graph I x),w e)/(n:ℝ)^(J.card-I.card) := by
  let key (y : Fin q→Fin n) := graph J (I.piecewise x y)
  let Q := typedPool J (graph I x)
  have lands (y : Fin q→Fin n) : key y∈Q := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨graph_legal ..,graph_parts ..⟩,?_⟩
    rintro ⟨i,v⟩ hv
    obtain ⟨hi,rfl⟩ := mem_graph.mp hv
    exact mem_graph.mpr ⟨sub hi,by simp [piecewise,hi]⟩
  have size (e) (he : e∈Q) :
      (univ.filter (fun y : Fin q→Fin n=>key y=e)).card=n^(q-(J.card-I.card)) := by
    obtain ⟨typed,through⟩ := mem_filter.mp he
    obtain ⟨physical,parts⟩ := mem_filter.mp typed
    obtain ⟨S,_,z,eq⟩ := transversal_iff_graph.mp (mem_partite.mp physical)
    have same := (congrArg (Finset.image Prod.fst) eq).trans (graph_parts S z)
    rw [parts] at same;subst S
    rw [eq] at through ⊢
    have agree (i) (hi : i∈I) : x i=z i :=
      (mem_graph.mp (through (mem_graph.mpr ⟨hi,rfl⟩))).2.symm
    have fibers : univ.filter (fun y : Fin q→Fin n => key y=graph J z)=
        univ.filter (fun y : Fin q→Fin n=>∀ i∈J \ I,y i=z i) := by
      ext y
      simp only [mem_filter,mem_univ,true_and,key,graph_eq_iff,mem_sdiff]
      constructor
      · intro ok i ⟨hi,free⟩;simpa [piecewise,free] using ok i hi
      · intro ok i hi;by_cases fixed : i∈I
        · simpa [piecewise,fixed] using agree i fixed
        · simpa [piecewise,fixed] using ok i ⟨hi,fixed⟩
    rw [fibers,pin_count,card_sdiff_of_subset sub]
  have count : (∑ y : Fin q→Fin n,w (key y))=(n:ℝ)^(q-(J.card-I.card))*(∑ e∈Q,w e) := by
    rw [←sum_fiberwise_of_maps_to (t:=Q) (g:=key) (fun y _ => lands y) (fun y=>w (key y)),mul_sum]
    apply sum_congr rfl
    intro e he
    rw [sum_congr rfl (fun y hy => congrArg w (mem_filter.mp hy).2),sum_const,nsmul_eq_mul,size e he,Nat.cast_pow]
  change (∑ y : Fin q→Fin n,w (key y))/(Fintype.card (Fin q→Fin n):ℝ)=_
  rw [count,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Nat.cast_pow]
  have bound := (J.card_le_univ.trans_eq (Fintype.card_fin q))
  have add : q-(J.card-I.card)+(J.card-I.card)=q := by omega
  have pow := congrArg (fun j : ℕ=>(n:ℝ)^j) add
  simp only [pow_add] at pow
  rw [←pow]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne n)))

/-- Subtracting the designated Y-copy commutes with each physical row sum. -/
theorem residual_projection (m : Finset (Fin q×Fin n)→ℕ) (Y : Finset (Finset (Fin q×Fin n)))
    (positive : ∀f∈Y,0 < m f) (J : Finset (Fin q)) (e : Finset (Fin q×Fin n)) :
    (∑ f∈typedPool J e,(Fractional.residual m Y f:ℝ)) =
      (Robust.projection m J e:ℝ)-ReserveThinning.faceProjection J e Y := by
  let P := typedPool J e
  have eq (f) : (Fractional.residual m Y f:ℝ)=(m f:ℝ)-(if f∈Y then 1 else 0:ℝ) := by
    by_cases h : f∈Y
    · simp only [Fractional.residual,h,ite_eq_left,Nat.cast_sub (show 1 ≤ m f from positive f h),Nat.cast_one]
    · simp [Fractional.residual,h]
  simp only [eq,sum_sub_distrib,Robust.projection,Nat.cast_sum,typedPool,ReserveThinning.faceProjection,
    ReserveThinning.intersectionCount]
  congr 1
  rw [sum_boole,filter_mem_eq_inter]

/-- The balanced demand and the measured ridge discrepancy of Y control every
projected residual row. The exact normalization is the physical discrepancy
divided by n, uniformly over every pair of types. -/
theorem residual_compatibility [NeZero n] (m : Finset (Fin q×Fin n)→ℕ) (Y : Finset (Finset (Fin q×Fin n)))
    (positive : ∀f∈Y,0 < m f) (balanced : Robust.Balanced q r n m) {δ : ℝ} (dn : 0≤δ)
    (reserve : ∀ e∈partite q n (r-1),∀ I∈ordinary q r,∀ J∈ordinary q r,e.image Prod.fst⊆I → e.image Prod.fst⊆J →
      |ReserveThinning.faceProjection I e Y-ReserveThinning.faceProjection J e Y|≤δ*n) :
    let row (I : Finset (Fin q)) (x : Fin q→Fin n) := (Fractional.residual m Y (graph I x):ℝ)
    ∀ I∈ordinary q r,∀ J∈ordinary q r,∀x,|project I (row J) x-project J (row I) x|≤r*δ := by
  intro row
  have localRow (I : Finset (Fin q)) : project I (row I)=row I := by
    funext x
    apply project_local
    intro a z
    change (Fractional.residual m Y (graph I (I.piecewise a z)):ℝ)=_
    rw [(graph_eq_iff I (I.piecewise a z) a).mpr (fun i hi=>by simp [piecewise,hi])]
  intro I hi J hj
  apply compatible_of_adjacent row dn (fun T _=>localRow T) _ _ _ (mem_ordinary.mp hi) (mem_ordinary.mp hj)
  intro S T sr tr size x
  let U := S∩T
  have rankU : U.card=r-1 := by dsimp only [U];omega
  let e := graph U x
  have epart : e∈partite q n (r-1) := rankU ▸ graph_legal U x
  have es : e.image Prod.fst⊆S := (graph_parts U x) ▸ inter_subset_left
  have et : e.image Prod.fst⊆T := (graph_parts U x) ▸ inter_subset_right
  have bal := balanced (r-1) (by omega) e epart S (mem_ordinary.mpr sr) T (mem_ordinary.mpr tr) es et
  have bound := reserve e epart S (mem_ordinary.mpr sr) T (mem_ordinary.mpr tr) es et
  have szS : S.card-U.card=1 := by rw [sr,rankU];omega
  have szT : T.card-U.card=1 := by rw [tr,rankU];omega
  change |project U (fun t=>(Fractional.residual m Y (graph S t):ℝ)) x-project U (fun t=>(Fractional.residual m Y (graph T t):ℝ)) x|≤δ
  rw [project_physical (I:=U) (J:=S) inter_subset_left (fun f=>(Fractional.residual m Y f:ℝ)) x,
    project_physical (I:=U) (J:=T) inter_subset_right (fun f=>(Fractional.residual m Y f:ℝ)) x,szS,szT,pow_one,
    residual_projection m Y positive S,residual_projection m Y positive T]
  change |((Robust.projection m S e:ℝ)-ReserveThinning.faceProjection S e Y)/n-
    ((Robust.projection m T e:ℝ)-ReserveThinning.faceProjection T e Y)/n|≤δ
  rw [bal,←sub_div,sub_sub_sub_cancel_left,abs_div,abs_of_nonneg (Nat.cast_nonneg n (α:=ℝ)),abs_sub_comm]
  exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))).mpr bound

end DesignThresholds.Bulk.Partite
