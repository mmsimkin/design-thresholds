module

public import DesignThresholds.ArcLoads

@[expose] public section

/-! A reusable router at one underlying physical face. The same candidate
partners serve every choice of equally numerous surviving terminals. -/
noncomputable section
namespace DesignThresholds.PartiteBox
open Finset
open scoped Classical

def includeTerminal {T A : Type} (s : Finset T) : ↥s⊕A → T⊕A := Sum.map Subtype.val id

structure Router (N P : Type) where
  Extra : Type
  [finite : Fintype Extra]
  near : N⊕Extra → P⊕Extra → Prop
  route : ∀ (s : Finset N) (t : Finset P),s.card=t.card →
    ∃ pairs : (↥s⊕Extra)≃(↥t⊕Extra),∀ a,near (includeTerminal s a) (includeTerminal t (pairs a))

attribute [instance] Router.finite

private theorem local_bound {S T A V : Type} [Fintype T] [Fintype A]
    (f : T↪V) (g : A→V) (d : ℕ) (limit : ∀ v,(univ.filter (fun a => g a=v)).card≤d)
    (v : V) (fixed : S⊕A) :
    (univ.filter (fun t : T⊕A => Sum.elim f g t=v ∨ ∃ e : A,fixed=.inr e ∧ t=.inr e)).card≤d+2 := by
  rw [filter_or]
  apply (card_union_le _ _).trans
  rw [fiber_sum_type]
  have repeated : (univ.filter (fun t : T⊕A => ∃ e : A,fixed=.inr e ∧ t=.inr e)).card≤1 := by
    refine card_le_one.mpr ?_
    intro a ha b hb
    obtain ⟨i,hi,rfl⟩ := (mem_filter.mp ha).2
    obtain ⟨j,hj,rfl⟩ := (mem_filter.mp hb).2
    rw [Sum.inr.inj (hi.symm.trans hj)]
  have first := embedding_fiber f v
  have second := limit v
  omega

set_option maxHeartbeats 650000 in
theorem bounded_router (N P : Type) [Fintype N] [Fintype P] (pos : 0<Fintype.card N+Fintype.card P) :
    ∃ G : Router N P,Fintype.card G.Extra≤585*(Fintype.card N+Fintype.card P) ∧
      (∀ a,(univ.filter (G.near a)).card≤119) ∧ (∀ b,(univ.filter (fun a => G.near a b)).card≤119) := by
  obtain ⟨k,lo,hi⟩ := Tower.graph_orders _ pos
  let g := Tower.graph k
  obtain ⟨both⟩ := Function.Embedding.nonempty_of_card_le (α:=N⊕P) (β:=g.Node) (by simpa using lo)
  let n : N ↪ g.Node := ⟨fun i => both (.inl i),fun _ _ h => Sum.inl.inj (both.injective h)⟩
  let p : P ↪ g.Node := ⟨fun i => both (.inr i),fun _ _ h => Sum.inr.inj (both.injective h)⟩
  let A := Arc g.Edge 9
  let tail (a : A) := (arcEnds g.ends a).1
  let head (a : A) := (arcEnds g.ends a).2
  have left (v : g.Node) : (univ.filter (fun a => tail a=v)).card≤117 :=
    (arc_degrees g.ends 9 v).1.le.trans (Nat.mul_le_mul_left 9 (Tower.graph_degree k v))
  have right (v : g.Node) : (univ.filter (fun a => head a=v)).card≤117 :=
    (arc_degrees g.ends 9 v).2.le.trans (Nat.mul_le_mul_left 9 (Tower.graph_degree k v))
  let src := Sum.elim n head
  let dst := Sum.elim p tail
  let near (a : N⊕A) (b : P⊕A) := src a=dst b ∨ ∃ e : A,a=.inr e ∧ b=.inr e
  have route (s : Finset N) (t : Finset P) (eq : s.card=t.card) :
      ∃ m : (↥s⊕A)≃(↥t⊕A),∀ a,near (includeTerminal s a) (includeTerminal t (m a)) := by
    let sn := (Function.Embedding.subtype (·∈s)).trans n
    let tp := (Function.Embedding.subtype (·∈t)).trans p
    obtain ⟨m,match'⟩ := expander_pairing g.ends (Tower.graph_expansion k) 9 (by norm_num) sn tp (by simpa using eq)
    refine ⟨m,?_⟩;intro a
    rcases match' a with same | ⟨e,ha,hb⟩
    · apply Or.inl
      have loc (b : ↥s⊕A) : src (includeTerminal s b)=Sum.elim sn head b := by cases b <;> rfl
      have atR (b : ↥t⊕A) : dst (includeTerminal t b)=Sum.elim tp tail b := by cases b <;> rfl
      rw [loc,atR];exact same
    · exact Or.inr ⟨e,congrArg (includeTerminal s) ha,congrArg (includeTerminal t) hb⟩
  refine ⟨⟨A,near,route⟩,(fiber_sum_bound tail 117 left).trans ?_,?_,?_⟩
  · exact (Nat.mul_le_mul_left 117 hi).trans_eq (by ring)
  · intro a
    convert local_bound p tail 117 left (src a) a using 1
    congr 1
    ext b
    simp only [mem_filter,mem_univ,true_and,near,dst]
    exact or_congr eq_comm Iff.rfl
  · intro b
    convert local_bound n head 117 right (dst b) b using 1
    congr 1
    ext a
    simp only [mem_filter,mem_univ,true_and,near,src]
    exact or_congr Iff.rfl (exists_congr (fun _ => and_comm))

/-- At an unused face the construction contributes zero extra copies. -/
theorem router_for (N P : Type) [Fintype N] [Fintype P] :
    ∃ G : Router N P,Fintype.card G.Extra≤585*(Fintype.card N+Fintype.card P) ∧
      (∀ a,(univ.filter (G.near a)).card≤119) ∧ (∀ b,(univ.filter (fun a => G.near a b)).card≤119) := by
  by_cases pos : 0<Fintype.card N+Fintype.card P
  · exact bounded_router N P pos
  · letI : IsEmpty N := Fintype.card_eq_zero_iff.mp (by omega)
    letI : IsEmpty P := Fintype.card_eq_zero_iff.mp (by omega)
    let G : Router N P := {
      Extra := Empty
      near := fun _ _ => False
      route := fun s t _ => ⟨Equiv.equivOfIsEmpty _ _,fun a => isEmptyElim a⟩ }
    exact ⟨G,by change Fintype.card Empty≤_;simp,fun a => isEmptyElim (α:=N⊕Empty) a,fun b => isEmptyElim (α:=P⊕Empty) b⟩

end DesignThresholds.PartiteBox
