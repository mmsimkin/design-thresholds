module

public import DesignThresholds.IntegralBox

@[expose] public section

/-! Bounded integral cycles in a tower of finite graphs. Joining every
vertex to its parent makes a square for each horizontal edge whose image
is one parent edge. These squares and the initial cycles span the entire
real circulation space, independently of the tower height. -/
noncomputable section
namespace DesignThresholds.PartiteBox.Tower
open Finset
open scoped Classical
variable {V U E F J : Type*} [Fintype E] [Fintype F] [Fintype U] [Fintype J]

def Circulation {V E : Type*} [Fintype E] (ends : E→V×V) (z : E→ℝ) :=
  ∀ f : V→ℝ,∑ e,z e*(f (ends e).2-f (ends e).1)=0

/-- A spanning collection of actual integer circulation columns. -/
structure CycleFamily (ends : E→V×V) (J : Type*) [Fintype J] (b : ℕ) where
  entry : E→J→ℤ
  support : ∀ j,(univ.filter (fun e => entry e j≠0)).card≤b
  unit : ∀ e j,|entry e j|≤1
  cycle : ∀ j,Circulation ends (fun e => (entry e j:ℝ))
  span : ∀ z,Circulation ends z → ∃ c : J→ℝ,∀ e,∑ j,(entry e j:ℝ)*c j=z e

def base (ends : E→V×V) (loops : ∀ e,(ends e).1=(ends e).2) : CycleFamily ends E 4 where
  entry := fun e j => if j=e then 1 else 0
  support := by
    intro j
    have eq : (univ.filter (fun e : E => (if j=e then (1:ℤ) else 0)≠0))={j} := by ext e;simp [eq_comm]
    rw [eq,card_singleton];decide
  unit := by intro e j;split <;> norm_num
  cycle := by intro j f;simp [loops]
  span := by intro z _;exact ⟨z,fun e => by simp [ite_mul]⟩

abbrev Edges (E F U : Type*) := E⊕(F⊕U)

def attachEnds (old : E→V×V) (new : F→U×U) (parent : U→V) : Edges E F U→(V⊕U)×(V⊕U)
  | .inl e => (.inl (old e).1,.inl (old e).2)
  | .inr (.inl f) => (.inr (new f).1,.inr (new f).2)
  | .inr (.inr u) => (.inl (parent u),.inr u)

def square (new : F→U×U) (parentEdge : F→E) (f : F) : Edges E F U→ℤ
  | .inl e => if parentEdge f=e then -1 else 0
  | .inr (.inl g) => if f=g then 1 else 0
  | .inr (.inr u) => (if (new f).1=u then 1 else 0)-(if (new f).2=u then 1 else 0)

private theorem square_support (new : F→U×U) (p : F→E) (f : F) :
    (univ.filter (fun e => square new p f e≠0)).card≤4 := by
  let four : Finset (Edges E F U) := {.inl (p f),.inr (.inl f),.inr (.inr (new f).1),.inr (.inr (new f).2)}
  have sub : univ.filter (fun e => square new p f e≠0)⊆four := by
    rintro (e|g|u) he
    · by_contra ne;exact (mem_filter.mp he).2 (ite_eq_right (fun eq => ne (by simp [four,eq])))
    · by_contra ne;exact (mem_filter.mp he).2 (ite_eq_right (fun eq => ne (by simp [four,eq])))
    · by_contra ne
      have a : (new f).1≠u := fun eq => ne (by simp [four,eq])
      have b : (new f).2≠u := fun eq => ne (by simp [four,eq])
      exact (mem_filter.mp he).2 (by simp [square,a,b])
  exact (card_le_card sub).trans (by
    dsimp [four]
    grw [card_insert_le,card_insert_le,card_insert_le]
    simp)

private theorem square_cycle (old : E→V×V) (new : F→U×U) (p : U→V) (pe : F→E)
    (mapEdge : ∀ f,old (pe f)=(p (new f).1,p (new f).2)) (f : F) :
    Circulation (attachEnds old new p) (fun e => (square new pe f e:ℝ)) := by
  intro g
  simp only [Fintype.sum_sum_type,square,attachEnds,Int.cast_ite,Int.cast_neg,Int.cast_one,
    Int.cast_zero,Int.cast_sub,sub_mul,ite_mul,neg_one_mul,one_mul,zero_mul,sum_sub_distrib]
  simp [mapEdge];ring

def liftEntry (w : E→J→ℤ) (new : F→U×U) (pe : F→E) : Edges E F U→J⊕F→ℤ :=
  fun e j => match j with
  | .inr f => square new pe f e
  | .inl j => match e with
    | .inl e => w e j
    | .inr _ => 0

/-- Pushing a top edge to its parent subtracts exactly one integral square.
No injectivity of the map on horizontal edges is required. -/
def attach (old : E→V×V) (new : F→U×U) (p : U→V) (pe : F→E)
    (mapEdge : ∀ f,old (pe f)=(p (new f).1,p (new f).2)) (w : CycleFamily old J 4) :
    CycleFamily (attachEnds old new p) (J⊕F) 4 where
  entry := liftEntry w.entry new pe
  support := by
    rintro (j|f)
    · have eq : univ.filter (fun e => liftEntry w.entry new pe e (.inl j)≠0)=
          (univ.filter (fun e => w.entry e j≠0)).map (Function.Embedding.inl) := by
        ext e; rw [mem_filter]; cases e <;> simp [liftEntry]
      rw [eq,card_map];exact w.support j
    · exact square_support new pe f
  unit := by
    rintro (e|g|u) (j|f)
    all_goals first | exact w.unit _ _ | (simp only [liftEntry,square];first | (split_ifs <;> norm_num) | norm_num)
  cycle := by
    rintro (j|f)
    · intro g
      simpa [Fintype.sum_sum_type,liftEntry,attachEnds] using w.cycle j (fun v => g (.inl v))
    · exact square_cycle old new p pe mapEdge f
  span := by
    intro z circ
    let H (f : F) := z (.inr (.inl f))
    let push (e : E) := z (.inl e)+∑ f,if pe f=e then H f else 0
    have paid (g : V→ℝ) := circ (Sum.elim g (fun u => g (p u)))
    have pushed : Circulation old push := by
      intro g
      let d (e : E) := g (old e).2-g (old e).1
      have gather : (∑ e,(∑ f,if pe f=e then H f else 0)*d e)=∑ f,H f*d (pe f) := by
        simp only [sum_mul,ite_mul,zero_mul]
        rw [sum_comm];simp
      have sum := paid g
      simp only [Fintype.sum_sum_type,attachEnds,Sum.elim_inl,Sum.elim_inr,sub_self,mul_zero,sum_const_zero,add_zero] at sum
      change (∑ e,push e*d e)=0
      simp only [push,add_mul,sum_add_distrib,gather,d,mapEdge]
      exact sum
    obtain ⟨coeff,rep⟩ := w.span push pushed
    refine ⟨Sum.elim coeff H,?_⟩
    rintro (e|g|u)
    · simp only [Fintype.sum_sum_type,liftEntry,square,rep,Sum.elim_inl,Sum.elim_inr,
        Int.cast_ite,Int.cast_neg,Int.cast_one,Int.cast_zero,ite_mul,neg_one_mul,zero_mul,push]
      have flip (f : F) : (if pe f=e then -H f else 0)= -(if pe f=e then H f else 0) := by split <;> simp
      simp only [flip,sum_neg_distrib];ring
    · simp [Fintype.sum_sum_type,liftEntry,square,ite_mul,H]
    · let d (v : V⊕U) : ℝ := if v=.inr u then 1 else 0
      have eq := circ d
      simp only [Fintype.sum_sum_type,attachEnds,d,Sum.inl_ne_inr,if_false,sub_self,mul_zero,
        sum_const_zero,zero_add,Sum.inr.injEq,sub_zero,mul_ite,mul_one] at eq
      simp only [Fintype.sum_sum_type,liftEntry,square,Sum.elim_inl,Sum.elim_inr,Int.cast_zero,zero_mul,sum_const_zero,
        zero_add,Int.cast_sub,Int.cast_ite,Int.cast_one,sub_mul,ite_mul,one_mul]
      simp only [sum_sub_distrib,mul_sub,mul_ite,mul_one,mul_zero,H] at eq ⊢
      simp at eq
      linarith only [eq]

end DesignThresholds.PartiteBox.Tower
