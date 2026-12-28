module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Tactic
public import DesignThresholds.BulkProduct

@[expose] public section

/-! Finite sampling without replacement for bounded-degree partite templates. -/
noncomputable section
namespace DesignThresholds.RankOne
open Finset
open scoped Classical
variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

/-- All images of a given size have the same number of preimages among
bijections of the two vertex sets. -/
theorem uniform_images (S : Finset V) (base : V≃W) :
    ∃ k : ℕ,∀ B : Finset W,B.card=S.card →
      ((univ : Finset (V≃W)).filter (fun f => S.map f.toEmbedding=B)).card=k := by
  let U := S.map base.toEmbedding
  let fiber (B : Finset W) := (univ : Finset (V≃W)).filter (fun f => S.map f.toEmbedding=B)
  refine ⟨(fiber U).card,?_⟩
  intro B size
  have equal : B.card=U.card := by simpa [U] using size
  let m := Fintype.equivOfCardEq (α:=↥B) (β:=↥U) (by simpa using equal)
  let perm := m.extendSubtype
  have maps : B.map perm.toEmbedding=U := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
      exact m.extendSubtype_mem x hx
    · simpa using equal.ge
  have undo : U.map perm.symm.toEmbedding=B := by
    rw [←maps,map_map];simp
  change (fiber B).card=(fiber U).card
  apply card_bij (fun f _ => f.trans perm)
  · intro f hf
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change S.map (f.toEmbedding.trans perm.toEmbedding)=U
    rw [← map_map,(mem_filter.mp hf).2,maps]
  · intro f hf g hg eq
    apply Equiv.ext
    exact fun i => perm.injective (congrArg (fun e : V≃W => e i) eq)
  · intro f hf
    refine ⟨f.trans perm.symm,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · change S.map (f.toEmbedding.trans perm.symm.toEmbedding)=B
      rw [← map_map,(mem_filter.mp hf).2,undo]
    · ext; simp

theorem choose_ratio (n b s : ℕ) (np : 0<n) (bn : b≤n) (sn : s≤n) :
    (b.choose s:ℝ)≤(n.choose s:ℝ)*((b:ℝ)/n)^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    by_cases bs : s+1≤b
    · have sb := Nat.le_of_lt bs
      have hn : 0<(n:ℝ) := Nat.cast_pos.mpr np
      have sp : (0:ℝ)<(s:ℝ)+1 := by positivity
      have B : (b.choose (s+1):ℝ)*(s+1)=(b.choose s:ℝ)*(b-s:ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq b s
      have N : (n.choose (s+1):ℝ)*(s+1)=(n.choose s:ℝ)*(n-s:ℝ) := by
        have : s≤n := by omega
        exact_mod_cast Nat.choose_succ_right_eq n s
      have scale : (b:ℝ)-s≤((n:ℝ)-s)*((b:ℝ)/n) := by
        rw [← mul_div_assoc,le_div_iff₀ hn]
        nlinarith only [mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ).mpr bn) (Nat.cast_nonneg s)]
      apply le_of_mul_le_mul_right (a:=(s:ℝ)+1) _ sp
      rw [B,pow_succ]
      have a := mul_le_mul_of_nonneg_right (ih (by omega)) (sub_nonneg.mpr (Nat.cast_le.mpr sb))
      have lifted := mul_le_mul_of_nonneg_left scale (show 0≤(n.choose s:ℝ)*((b:ℝ)/n)^s by positivity)
      linarith only [a,lifted,congrArg (fun t : ℝ => t*((b:ℝ)/n)^s*((b:ℝ)/n)) N]
    · rw [Nat.choose_eq_zero_of_lt (by omega : b<s+1),Nat.cast_zero]; positivity

/-- A uniform random bijection maps every member of S inside B with
probability at most (|B|/|W|)^|S|. No draw-with-replacement relaxation
is applied to the graph degrees. -/
theorem bijection_probability (base : V≃W) (np : 0<Fintype.card W) (S : Finset V) (B : Finset W) :
    (((univ : Finset (V≃W)).filter (fun f => S.map f.toEmbedding⊆B)).card:ℝ) ≤
      (Fintype.card (V≃W):ℝ)*((B.card:ℝ)/(Fintype.card W))^S.card := by
  obtain ⟨k,constant⟩ := uniform_images S base
  let f (g : V≃W) := S.map g.toEmbedding
  have sums (U : Finset W) :
      ((univ : Finset (V≃W)).filter (fun g => f g⊆U)).card=U.card.choose S.card*k := by
    have eq (g : V≃W) : f g∈U.powersetCard S.card ↔ f g⊆U := by simp [f]
    calc
      _ = ∑ u∈U.powersetCard S.card,((univ : Finset (V≃W)).filter (fun g => f g=u)).card := by
        rw [sum_card_fiberwise_eq_card_filter]; simp only [eq]
      _ = _ := by
        rw [sum_const_nat (fun u hu => constant u (mem_powersetCard.mp hu).2),card_powersetCard]
  have top := sums univ
  simp only [subset_univ,filter_true,card_univ] at top
  have sub := card_le_univ S
  rw [Fintype.card_congr base] at sub
  have ratio := choose_ratio (Fintype.card W) B.card S.card np (card_le_univ _) sub
  change (((univ : Finset (V≃W)).filter (fun g => f g⊆B)).card:ℝ)≤_
  rw [sums B,top,Nat.cast_mul,Nat.cast_mul]
  calc
    _ ≤ ((Fintype.card W).choose S.card*((B.card:ℝ)/Fintype.card W)^S.card)*k :=
      mul_le_mul_of_nonneg_right ratio (Nat.cast_nonneg _)
    _ = _ := by ring

end DesignThresholds.RankOne

namespace DesignThresholds.RankOne
open Finset
open scoped Classical
noncomputable section

/-- A uniform finite entropy bound in multiplicative form. -/
theorem choose_tilt (n s : ℕ) (ns : 0<s) (sn : s≤n) :
    (n.choose s:ℝ)≤(3*(n:ℝ)/s)^s := by
  have sp : 0<(s:ℝ) := Nat.cast_pos.mpr ns
  have np : 0<(n:ℝ) := Nat.cast_pos.mpr (ns.trans_le sn)
  let z := (s:ℝ)/n
  have zp : 0<z := div_pos sp np
  have single : z^s*(n.choose s:ℝ)≤(1+z)^n := by
    rw [add_comm (1:ℝ) z,add_pow]
    simpa only [one_pow,mul_one] using (single_le_sum (s:=range (n+1))
      (f:=fun j => z^j*(1:ℝ)^(n-j)*(n.choose j:ℝ)) (fun j _ => by positivity) (mem_range.mpr (by omega : s<n+1)))
  have powcap : (1+z)^n≤Real.exp (s:ℝ) := by
    have bound := pow_le_pow_left₀ (by positivity : 0≤1+z) (by linarith only [Real.add_one_le_exp z] : 1+z≤Real.exp z) n
    rw [← Real.exp_natCast_mul,show (n:ℝ)*z=s by dsimp [z]; field_simp] at bound
    exact bound
  have small : Real.exp (s:ℝ)≤(3:ℝ)^s := by
    rw [← mul_one (s:ℝ),Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le s
  have pos := pow_pos zp s
  apply le_of_mul_le_mul_left (a:=z^s) _ pos
  rw [← mul_pow,show z*(3*(n:ℝ)/s)=3 by dsimp [z]; field_simp]
  exact single.trans (powcap.trans small)

theorem expansion_cost (m a : ℕ) (large : 2≤m) (positive : 0<a) (small : 2*a≤3*m+1) :
    ((3*m).choose a:ℝ)*((2*m).choose a:ℝ)*(((a:ℝ)/(2*m))^(2*a))^32≤(1/4:ℝ)^a := by
  have mp : 0<(m:ℝ) := Nat.cast_pos.mpr (by omega)
  have ap : 0<(a:ℝ) := Nat.cast_pos.mpr positive
  have one := choose_tilt (3*m) a positive (by omega)
  have two := choose_tilt (2*m) a positive (by omega)
  push_cast at one two
  let x := (a:ℝ)/(2*m)
  have xp : 0≤x := by dsimp [x]; positivity
  have xl : x≤7/8 := by
    apply (div_le_iff₀ (by positivity : 0<2*(m:ℝ))).mpr
    have cm : (2:ℝ)≤m := by exact_mod_cast large
    have cs : 2*(a:ℝ)≤3*(m:ℝ)+1 := by exact_mod_cast small
    linarith only [cm,cs]
  have split : (x^(2*a))^32=(x^64)^a := by rw [← pow_mul,←pow_mul]; congr 1;omega
  have cancel : (3*(3*(m:ℝ))/a)*(3*(2*(m:ℝ))/a)*x^2=27/2 := by dsimp [x];field_simp;ring
  have cost : (3*(3*(m:ℝ))/a)*(3*(2*(m:ℝ))/a)*x^64≤1/4 := by
    rw [show 64=2+62 by rfl,pow_add,←mul_assoc,cancel]
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ xp xl 62) (by norm_num)).trans
    norm_num
  change _*_*(x^(2*a))^32≤_
  rw [split]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul one two (Nat.cast_nonneg _) (by positivity)) (by positivity : 0≤(x^64)^a)).trans
  rw [←mul_pow,←mul_pow]
  exact pow_le_pow_left₀ (by positivity) cost a

end
end DesignThresholds.RankOne

namespace DesignThresholds.RankOne
open Finset
open scoped Classical
noncomputable section
variable {L R : Type*} [DecidableEq L] [DecidableEq R] [Fintype L] [Fintype R]

abbrev Shuffle (L R : Type*) := (L×Fin 2)≃(R×Fin 3)
abbrev Shuffles (L R : Type*) := Fin 32→Shuffle L R

def inside (S : Finset L) (T : Finset R) := (univ : Finset (Shuffle L R)).filter
  (fun f => (S×ˢ(univ : Finset (Fin 2))).map f.toEmbedding⊆T×ˢ(univ : Finset (Fin 3)))

def hits (x : Shuffles L R) (l : L) (r : R) := ∃ j i,(x j (l,i)).1=r

def failures (S : Finset L) (T : Finset R) := Fintype.piFinset (fun _ : Fin 32 => inside S T)

theorem trapped (x : Shuffles L R) (S : Finset L) (T : Finset R)
    (poor : ∀ l∈S,∀ r,hits x l r → r∈T) : x∈failures S T := by
  apply Fintype.mem_piFinset.mpr
  intro j
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro p hp
  obtain ⟨⟨l,i⟩,h,rfl⟩ := mem_map.mp hp
  exact mem_product.mpr ⟨poor l (mem_product.mp h).1 _ ⟨j,i,rfl⟩,mem_univ _⟩

/-- A pair of physical source/target sets of size a in a 3m to 2m core.
The 2 and 3 clones ensure a hard degree cap on both sides. -/
theorem failed_count {m a : ℕ} (large : 2≤m) (lcard : Fintype.card L=3*m) (rcard : Fintype.card R=2*m)
    (S : Finset L) (T : Finset R) (scard : S.card=a) (tcard : T.card=a) :
    ((failures S T).card:ℝ)≤Fintype.card (Shuffles L R)*(((a:ℝ)/(2*m))^(2*a))^32 := by
  let eq := Fintype.equivOfCardEq (α:=L×Fin 2) (β:=R×Fin 3) (by simp [lcard,rcard];omega)
  have cap := bijection_probability eq (by simp [rcard];omega) (S×ˢ(univ : Finset (Fin 2))) (T×ˢ(univ : Finset (Fin 3)))
  change ((inside S T).card:ℝ)≤_ at cap
  simp only [Fintype.card_prod,Fintype.card_fin,Finset.card_product,card_univ,scard,tcard,rcard] at cap
  push_cast at cap
  have norm : ((a:ℝ)*3)/(2*m*3)=(a:ℝ)/(2*m) := by ring
  rw [norm,Nat.mul_comm a 2] at cap
  change ((Fintype.piFinset (fun _ : Fin 32 => inside S T)).card:ℝ)≤_
  rw [Fintype.card_piFinset]
  simpa [Shuffles,Fintype.card_pi,mul_pow] using (pow_le_pow_left₀ (Nat.cast_nonneg _) cap 32)

private theorem union_le_const {ι α : Type*} [DecidableEq α] (U : Finset ι) (family : ι→Finset α) (c : ℝ)
    (cost : ∀ i∈U,((family i).card:ℝ)≤c) : ((U.biUnion family).card:ℝ)≤U.card*c := by
  have cap := Nat.cast_le (α:=ℝ).mpr (card_biUnion_le (s:=U) (t:=family))
  rw [Nat.cast_sum] at cap
  exact cap.trans ((sum_le_sum cost).trans_eq (by simp))

set_option maxHeartbeats 1600000 in
theorem core_exists {m : ℕ} (large : 2≤m) (lcard : Fintype.card L=3*m) (rcard : Fintype.card R=2*m) :
    ∃ x : Shuffles L R,∀ S : Finset L,2*S.card≤3*m+1 →
      S.card≤((univ : Finset R).filter (fun r => ∃ l∈S,hits x l r)).card := by
  let eq := Fintype.equivOfCardEq (α:=L×Fin 2) (β:=R×Fin 3) (by simp [lcard,rcard];omega)
  haveI : Nonempty (Shuffles L R) := ⟨fun _ => eq⟩
  let count := (Fintype.card (Shuffles L R):ℝ)
  have positive : 0<count := Nat.cast_pos.mpr Fintype.card_pos
  let T (a : ℕ) := ((univ : Finset L).powersetCard a)×ˢ((univ : Finset R).powersetCard a)
  let level (a : ℕ) := if 2*a≤3*m+1 then (T a).biUnion (fun p => failures p.1 p.2) else ∅
  have per (j : ℕ) : ((level (j+1)).card:ℝ)≤(count/4)*(1/2:ℝ)^j := by
    let a := j+1
    by_cases small : 2*a≤3*m+1
    · let family (t : Finset L × Finset R) := failures t.1 t.2
      let rate := (((a:ℝ)/(2*m))^(2*a))^32
      have single (t : Finset L × Finset R) (ht : t∈T a) :
          ((family t).card:ℝ)≤count*rate := by
        have inL : t.1∈(univ : Finset L).powersetCard a := (mem_product.mp ht).1
        have inR : t.2∈(univ : Finset R).powersetCard a := (mem_product.mp ht).2
        have ls : t.1.card=a := (mem_powersetCard.mp inL).2
        have rs : t.2.card=a := (mem_powersetCard.mp inR).2
        exact failed_count (m:=m) (a:=a) (L:=L) (R:=R) large lcard rcard t.1 t.2 ls rs
      have each := union_le_const (T a) family (count*rate) single
      have cs : (T a).card=(3*m).choose a*(2*m).choose a := by simp [T,lcard,rcard]
      rw [cs,Nat.cast_mul] at each
      have numeric := expansion_cost m a large (Nat.succ_pos _) small
      have shrinks := (mul_le_mul_of_nonneg_left numeric positive.le)
      have finish := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/4) (by norm_num : (1/4:ℝ)≤1/2) j
      have fin := mul_le_mul_of_nonneg_left finish (show 0≤count/4 by positivity)
      change ((level a).card:ℝ)≤_
      rw [show level a=(T a).biUnion (fun p => failures p.1 p.2) from ite_eq_left small]
      change count*(((3*m).choose a:ℝ)*((2*m).choose a:ℝ)*rate)≤count*(1/4:ℝ)^(j+1) at shrinks
      rw [pow_succ] at shrinks
      change (((T a).biUnion family).card:ℝ)≤_
      linarith only [each,shrinks,fin]
    · rw [show level (j+1)=∅ from ite_eq_right small];simp;positivity
  let bad := (range (3*m)).biUnion (fun j => level (j+1))
  have bound : (bad.card:ℝ)<count := by
    have raw := Nat.cast_le (α:=ℝ).mpr (card_biUnion_le (s:=range (3*m)) (t:=fun j => level (j+1)))
    push_cast at raw
    have total := sum_le_sum (s:=range (3*m)) (fun j _ => per j)
    rw [← mul_sum] at total
    have geo := mul_le_mul_of_nonneg_left (sum_geometric_two_le (3*m)) (show 0≤count/4 by positivity)
    change ((range (3*m)).biUnion (fun j => level (j+1))).card < count
    linarith only [raw,total,geo,positive]
  obtain ⟨x,hx⟩ : ∃ x : Shuffles L R,x∉bad := by
    by_contra! all
    have full : bad=univ := eq_univ_of_forall all
    simp [full,count] at bound
  refine ⟨x,?_⟩
  intro S small
  by_contra! poor
  let N := (univ : Finset R).filter (fun r => ∃ l∈S,hits x l r)
  have cap : S.card≤(univ : Finset R).card := by rw [card_univ,rcard];omega
  obtain ⟨T',sub,_,size⟩ := exists_subsuperset_card_eq (subset_univ N) poor.le cap
  have pair : (S,T')∈T S.card := mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,
    mem_powersetCard.mpr ⟨subset_univ _,size⟩⟩
  have actual := trapped x S T' (fun l hl r hit => sub (mem_filter.mpr ⟨mem_univ _,l,hl,hit⟩))
  apply hx
  have sz : 0<S.card := Nat.zero_lt_of_lt poor
  have capL := card_le_univ S
  rw [lcard] at capL
  refine mem_biUnion.mpr ⟨S.card-1,mem_range.mpr (by omega),?_⟩
  rw [Nat.sub_add_cancel sz,show level S.card= _ from ite_eq_left small]
  exact mem_biUnion.mpr ⟨(S,T'),pair,actual⟩

end
end DesignThresholds.RankOne

namespace DesignThresholds.RankOne
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def coreEdge (C : Finset V) (x : Shuffles V ↥C) (v w : V) :=
  (∃ hw : w∈C,hits x v ⟨w,hw⟩) ∨ (∃ hv : v∈C,hits x w ⟨v,hv⟩)

/-- A single symmetric graph on 3m labels, 2m of which are permanent.
It expands all sets up to half the sites into the permanent labels. -/
theorem flexible_core {m : ℕ} (large : 2≤m) (vcard : Fintype.card V=3*m)
    (C : Finset V) (ccard : C.card=2*m) :
    ∃ edges : V→V→Prop,Symmetric edges ∧
      (∀ v,((univ : Finset V).filter (edges v)).card≤160) ∧
      ∀ S : Finset V,2*S.card≤3*m+1 → S.card≤(C.filter (fun w => ∃ v∈S,edges v w)).card := by
  obtain ⟨x,expands⟩ := core_exists (L:=V) (R:=↥C) large vcard (by simpa using ccard)
  refine ⟨coreEdge C x,fun _ _ => Or.symm,?_,?_⟩
  · intro v
    let out := (univ : Finset (Fin 32×Fin 2)).image (fun p => ((x p.1 (v,p.2)).1).val)
    have bound : out.card≤64 := card_image_le.trans (by decide)
    by_cases fixed : v∈C
    · let back := (univ : Finset (Fin 32×Fin 3)).image (fun p => ((x p.1).symm (⟨v,fixed⟩,p.2)).1)
      have bound' : back.card≤96 := card_image_le.trans (by decide)
      have inc : univ.filter (coreEdge C x v)⊆out∪back := by
        intro t ht
        rcases (mem_filter.mp ht).2 with ⟨h,j,i,hit⟩|⟨h,j,i,hit⟩
        · exact mem_union_left _ (mem_image.mpr ⟨(j,i),mem_univ _,congrArg Subtype.val hit⟩)
        · have eq : (x j) (t,i)=(⟨v,fixed⟩,((x j) (t,i)).2) := Prod.ext hit rfl
          have rev := congrArg Prod.fst ((x j).symm_apply_eq.mpr eq.symm)
          exact mem_union_right _ (mem_image.mpr ⟨(j,((x j) (t,i)).2),mem_univ _,rev⟩)
      exact (card_le_card inc).trans ((card_union_le ..).trans (by omega))
    · have inc : univ.filter (coreEdge C x v)⊆out := by
        intro t ht
        rcases (mem_filter.mp ht).2 with ⟨h,j,i,hit⟩|⟨h,_⟩
        · exact mem_image.mpr ⟨(j,i),mem_univ _,congrArg Subtype.val hit⟩
        · exact (fixed h).elim
      exact (card_le_card inc).trans (by omega)
  · intro S small
    let near := (univ : Finset ↥C).filter (fun w => ∃ v∈S,hits x v w)
    have sub : near.map (Function.Embedding.subtype _)⊆C.filter (fun w => ∃ v∈S,coreEdge C x v w) := by
      intro w hw
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hw
      obtain ⟨l,hl,edge⟩ := (mem_filter.mp hv).2
      exact mem_filter.mpr ⟨v.property,l,hl,Or.inl ⟨v.property,edge⟩⟩
    exact (expands S small).trans (by simpa only [card_map,near] using card_le_card sub)

end
end DesignThresholds.RankOne
