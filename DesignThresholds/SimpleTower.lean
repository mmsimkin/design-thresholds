module

public import DesignThresholds.GabberTower
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! A simple graph realization of the graph input to Appendix A.2.
Replacing every indexed edge by a three-edge path also turns each old
loop into a triangle. All subdivision vertices are private. -/
noncomputable section
namespace DesignThresholds.PartiteBox.Tower.Subdivision
open Finset
open scoped Classical
variable {V E J : Type*} [Fintype E]

abbrev Node (V E : Type*) := V⊕(E⊕E)
abbrev Edge (E : Type*) := E⊕(E⊕E)
def leftNode (e : E) : Node V E := .inr (.inl e)
def rightNode (e : E) : Node V E := .inr (.inr e)
def liftEnds (ends : E→V×V) : Edge E→Node V E×Node V E
  | .inl e => (.inl (ends e).1,leftNode e)
  | .inr (.inl e) => (leftNode e,rightNode e)
  | .inr (.inr e) => (rightNode e,.inl (ends e).2)
def original : Edge E→E := Sum.elim id (Sum.elim id id)

variable (ends : E→V×V)

def graph : SimpleGraph (Node V E) := SimpleGraph.fromRel fun x y=>∃e,liftEnds ends e=(x,y)

omit [Fintype E] in
theorem different (i : Edge E) : (liftEnds ends i).1≠(liftEnds ends i).2 := by
  rcases i with e|e|e <;> simp [liftEnds,leftNode,rightNode]

omit [Fintype E] in
theorem unique_edges (i j : Edge E) :
    (liftEnds ends i=liftEnds ends j ∨ liftEnds ends i=(liftEnds ends j).swap) ↔ i=j := by
  rcases i with a|a|a <;> rcases j with b|b|b <;> simp [liftEnds,leftNode,rightNode] <;> rintro rfl <;> rfl

omit [Fintype E] in
theorem adjacency (x y : Node V E) :
    (graph ends).Adj x y ↔ ∃i,liftEnds ends i=(x,y) ∨ liftEnds ends i=(y,x) := by
  simp only [graph,SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_,⟨i,hi⟩|⟨i,hi⟩⟩
    exacts [⟨i,Or.inl hi⟩,⟨i,Or.inr hi⟩]
  · rintro ⟨i,eq|eq⟩
    · exact ⟨by simpa [eq] using different ends i,Or.inl ⟨i,eq⟩⟩
    · exact ⟨by simpa [eq] using (different ends i).symm,Or.inr ⟨i,eq⟩⟩

theorem degrees (v : Node V E) :
    valency (liftEnds ends) v=Sum.elim (valency ends) (fun _=>2) v := by
  rcases v with v|e|e <;> simp [valency,liftEnds,Fintype.sum_sum_type,leftNode,rightNode,sum_add_distrib]

variable [Fintype V]

private def tails (S : Finset V) := univ.filter (fun e=>(ends e).1∈S)

omit [Fintype V] in
private theorem tail_count {D : ℕ} (bound : ∀v,valency ends v≤D) (S : Finset V) :
    (tails ends S).card≤S.card*D := by
  unfold tails
  rw [←sum_card_fiberwise_eq_card_filter]
  apply (sum_le_sum (g:=fun _=>D) ?_).trans_eq (by simp)
  intro v _
  apply le_trans _ (bound v)
  simp [valency,sum_add_distrib]

omit [Fintype V] in
private theorem site_count {D : ℕ} (bound : ∀v,valency ends v≤D) (S : Finset (Node V E)) :
    S.card≤(2*D+1)*S.toLeft.card+2*(cut (liftEnds ends) S).card ∧
      (cut ends S.toLeft).card≤(cut (liftEnds ends) S).card := by
  let C := cut (liftEnds ends) S
  let H := C.image original
  have small := card_image_le (s:=C) (f:=original (E:=E))
  have hit (e : E) :
      e∉H → ((Sum.inl (ends e).1 : Node V E)∈S ↔ leftNode e∈S) ∧
        (leftNode e∈S ↔ rightNode e∈S) ∧ (rightNode e∈S ↔ Sum.inl (ends e).2∈S) := by
    intro miss
    have stay (i : Edge E) (hi : original i=e) : (liftEnds ends i).1∈S ↔ (liftEnds ends i).2∈S := by
      have out : i∉C := fun hi' => miss (mem_image.mpr ⟨i,hi',hi⟩)
      simp only [C,cut,mem_filter,mem_univ,true_and,cross] at out;tauto
    exact ⟨stay (.inl e) rfl,stay (.inr (.inl e)) rfl,stay (.inr (.inr e)) rfl⟩
  have cap (U : Finset E) (incl : ∀ e∈U,leftNode e∈S ∨ rightNode e∈S) :
      U.card≤S.toLeft.card*D+C.card := by
    have sub : U⊆tails ends S.toLeft∪H := by
      intro e he
      by_cases present : e∈H
      · exact mem_union_right _ present
      · have h := hit e present
        have a := h.1.mpr ((incl e he).elim id h.2.1.mpr)
        exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,mem_toLeft.mpr a⟩)
    exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add (tail_count ends bound S.toLeft) small))
  have one := cap S.toRight.toLeft (fun e he=>Or.inl (mem_toRight.mp (mem_toLeft.mp he)))
  have two := cap S.toRight.toRight (fun e he=>Or.inr (mem_toRight.mp (mem_toRight.mp he)))
  have total := card_toLeft_add_card_toRight (u:=S)
  have sum := card_toLeft_add_card_toRight (u:=S.toRight)
  constructor
  · dsimp [C] at *
    rw [add_mul,one_mul,Nat.mul_assoc,Nat.mul_comm D]
    omega
  · apply (card_le_card (show cut ends S.toLeft⊆H from ?_)).trans small
    intro e he
    by_contra no
    have chain := (hit e no).1.trans ((hit e no).2.1.trans (hit e no).2.2)
    simp only [cut,cross,mem_filter,mem_univ,true_and,mem_toLeft] at he
    tauto

theorem expansion {D : ℕ} (bound : ∀v,valency ends v≤D) {a : ℝ} (ap : 0<a)
    (expands : ∀W:Finset V,2*W.card≤Fintype.card V → a*W.card≤((cut ends W).card:ℝ))
    (S : Finset (Node V E)) (small : 2*S.card≤Fintype.card (Node V E)) :
    a/((2*(D:ℝ)+1)+2*a)*S.card≤((cut (liftEnds ends) S).card:ℝ) := by
  have boundSide (U : Finset (Node V E)) (half : 2*U.toLeft.card≤Fintype.card V) :
      a*U.card≤((2*(D:ℝ)+1)+2*a)*(cut (liftEnds ends) U).card := by
    obtain ⟨sz,cutle⟩ := site_count ends bound U
    have size : (U.card:ℝ)≤(2*(D:ℝ)+1)*U.toLeft.card+2*(cut (liftEnds ends) U).card := by exact_mod_cast sz
    have crossing := (expands U.toLeft half).trans (Nat.cast_le.mpr cutle)
    nlinarith only [mul_le_mul_of_nonneg_left size ap.le,
      mul_le_mul_of_nonneg_left crossing (show 0≤2*(D:ℝ)+1 by positivity)]
  have goal : a*S.card≤((2*(D:ℝ)+1)+2*a)*(cut (liftEnds ends) S).card := by
    by_cases half : 2*S.toLeft.card≤Fintype.card V
    · exact boundSide S half
    let U := univ\S
    have orig : U.toLeft=univ\S.toLeft := by ext v;simp [U]
    have cnt := card_sdiff_add_card_eq_card (subset_univ S.toLeft)
    rw [card_univ] at cnt
    have b := boundSide U (by rw [orig];omega)
    have eq : cut (liftEnds ends) U=cut (liftEnds ends) S := by ext e;simp [U,cut,cross,or_comm]
    rw [eq] at b
    have both := card_sdiff_add_card_eq_card (subset_univ S)
    simp only [card_univ] at both
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (show S.card≤U.card by dsimp [U];omega)) ap.le).trans b
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)];simpa [mul_comm] using goal

theorem order_bound {D : ℕ} (bound : ∀v,valency ends v≤D) :
    Fintype.card V≤Fintype.card (Node V E) ∧ Fintype.card (Node V E)≤(1+2*D)*Fintype.card V := by
  have edge := tail_count ends bound univ
  simp [tails] at edge
  simp only [Node,Fintype.card_sum,add_mul,one_mul,mul_assoc,mul_comm D]
  omega

omit [Fintype V] in
theorem lift_cycle (z : E→ℝ) (circ : Circulation ends z) :
    Circulation (liftEnds ends) (fun i=>z (original i)) := by
  intro f
  have old := circ (fun v=>f (.inl v))
  simp only [Fintype.sum_sum_type,original,Sum.elim_inl,Sum.elim_inr,id_eq,liftEnds,mul_sub,sum_sub_distrib]
  simp only [mul_sub,sum_sub_distrib] at old
  linarith only [old]

omit [Fintype V] in
def cycles [Fintype J] {b : ℕ} (w : CycleFamily ends J b) :
    CycleFamily (liftEnds ends) J (3*b) where
  entry i j := w.entry (original i) j
  support j := by
    have eq : (univ.filter (fun i : Edge E=>w.entry (original i) j≠0)).card =
        3*(univ.filter (fun e=>w.entry e j≠0)).card := by
      let A := univ.filter (fun e=>w.entry e j≠0)
      have parts : univ.filter (fun i : Edge E=>w.entry (original i) j≠0)=A.disjSum (A.disjSum A) := by
        ext i
        rcases i with i|i|i <;> simp [A,original]
      rw [parts,card_disjSum,card_disjSum]
      change A.card+(A.card+A.card)=3*A.card
      omega
    exact eq.le.trans (Nat.mul_le_mul_left _ (w.support j))
  unit i j := w.unit _ j
  cycle j := lift_cycle ends _ (w.cycle j)
  span z circ := by
    let prior (e : E) := z (.inl e)
    have copies (e : E) : z (.inl e)=z (.inr (.inl e)) ∧ z (.inr (.inl e))=z (.inr (.inr e)) := by
      have l := circ (fun v=>if v=leftNode e then 1 else 0)
      have r := circ (fun v=>if v=rightNode e then 1 else 0)
      simp [Fintype.sum_sum_type,liftEnds,leftNode,rightNode,mul_sub,mul_ite,sum_sub_distrib] at l r
      exact ⟨by linarith only [l],by linarith only [r]⟩
    have match_ (i : Edge E) : z i=prior (original i) := by
      rcases i with e|e|e
      exacts [rfl,(copies e).1.symm,((copies e).1.trans (copies e).2).symm]
    have old : Circulation ends prior := by
      intro f
      let g : Node V E→ℝ := Sum.elim f (fun _=>0)
      have paid := circ g
      simp only [Fintype.sum_sum_type,liftEnds,leftNode,rightNode,g,Sum.elim_inl,Sum.elim_inr,sub_zero,sub_self,mul_zero,
        sum_const_zero,zero_add,zero_sub,mul_neg,sum_neg_distrib] at paid
      have eq (e : E) : z (.inr (.inr e))=prior e := match_ _
      simp_rw [eq] at paid
      simp only [prior] at *
      simp only [mul_sub,sum_sub_distrib]
      linarith only [paid]
    obtain ⟨c,rep⟩ := w.span prior old
    exact ⟨c,fun i=>(rep _).trans (match_ i).symm⟩


theorem neighbor_degree (v : Node V E) : (graph ends).degree v≤valency (liftEnds ends) v := by
  let d := liftEnds ends
  let A := univ.filter (fun i=>(d i).1=v)
  let B := univ.filter (fun i=>(d i).2=v)
  have sub : (graph ends).neighborFinset v⊆A.image (fun i=>(d i).2)∪B.image (fun i=>(d i).1) := by
    intro u hu
    obtain ⟨i,eq|eq⟩ := (adjacency ends v u).mp (((graph ends).mem_neighborFinset v u).mp hu)
    · exact mem_union_left _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,congrArg Prod.fst eq⟩,congrArg Prod.snd eq⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,congrArg Prod.snd eq⟩,congrArg Prod.fst eq⟩)
  have size := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le))
  change ((graph ends).neighborFinset v).card ≤ valency (liftEnds ends) v
  apply size.trans_eq
  rw [valency,sum_add_distrib]
  simp only [A,B,Finset.card_filter,d]
  congr 1 <;> apply sum_congr rfl <;> intro i _ <;> split_ifs <;> rfl

omit [Fintype E] [Fintype V] in
private theorem reachable {x y : Node V E} (path : Path (liftEnds ends) x y) : (graph ends).Reachable x y := by
  induction path with
  | rel a b h =>
    obtain ⟨i,hi⟩ := h
    exact ((adjacency ends a b).mpr ⟨i,Or.inl hi⟩).reachable
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

/-- Every positive scale m has a connected finite simple graph of size
between m and 135m, with maximum degree 13, edge expansion at least 1/227,
and integral real-cycle generators supported on at most twelve edges with
coefficients in {-1,0,1}. The unique oriented edge indices give the actual
edges of the simple graph, also for singleton and small tower levels. -/
theorem simple_graphs (m : ℕ) (mp : 0 < m) : ∃ k : ℕ,
    let F := Tower.graph k
    let G := graph F.ends
    let d := liftEnds F.ends
    m≤Fintype.card (Node F.Node F.Edge) ∧ Fintype.card (Node F.Node F.Edge)≤135*m ∧
    G.Connected ∧ (∀v,G.degree v≤13) ∧
    (∀x y,G.Adj x y ↔ ∃i,d i=(x,y) ∨ d i=(y,x)) ∧
    (∀i j,(d i=d j ∨ d i=(d j).swap) ↔ i=j) ∧
    (∀ S : Finset (Node F.Node F.Edge),2*S.card≤Fintype.card (Node F.Node F.Edge) →
      (1/227:ℝ)*S.card≤((cut d S).card:ℝ)) ∧ Nonempty (CycleFamily d F.Rel 12) := by
  obtain ⟨k,ge,le⟩ := graph_orders m mp
  refine ⟨k,?_⟩
  let F := Tower.graph k
  have deg := graph_degree k
  have sz := order_bound F.ends deg
  have exp (S : Finset (Node F.Node F.Edge)) (half : 2*S.card≤Fintype.card (Node F.Node F.Edge)) :
      (1/227:ℝ)*S.card≤((cut (liftEnds F.ends) S).card:ℝ) := by
    convert expansion F.ends deg (by norm_num : (0:ℝ)<3/25) (graph_expansion k) S half using 1
    norm_num
  letI ink : Nonempty (Node F.Node F.Edge) := ⟨.inl ((Tower.graph k).top 0)⟩
  refine ⟨ge.trans sz.1,sz.2.trans ?_,⟨fun x y=>reachable F.ends (connected_of_expansion _ (by norm_num : (0:ℝ)<1/227) exp x y)⟩,
    ?_,adjacency F.ends,unique_edges F.ends,exp,⟨cycles F.ends F.cycles⟩⟩
  · change 27*Fintype.card (Tower.graph k).Node≤135*m
    omega
  · intro v
    apply (neighbor_degree F.ends v).trans
    rw [degrees]
    rcases v with v|e
    exacts [deg v,by norm_num]

end DesignThresholds.PartiteBox.Tower.Subdivision
