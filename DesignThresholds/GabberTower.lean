module

public import DesignThresholds.GabberGalil.Cut
public import DesignThresholds.DyadicTower

@[expose] public section

/-! The graph family for the partite box lemma, with explicit uniform
degree, expansion, order gaps and integral generators of the cycle space. -/
noncomputable section
namespace DesignThresholds.PartiteBox.Tower
open Finset Cslib Cslib.RotationMap
open scoped Classical

def torusMoves (k : ℕ) := gabberGalilMove (2^k)

theorem compatible_moves (k : ℕ) (l : Fin 4) (u : Torus (k+1)) :
    lowerLevel k (torusMoves (k+1) l u)=torusMoves k l (lowerLevel k u) := by
  rcases u with ⟨x,y⟩
  fin_cases l <;> ext <;>
    simp [torusMoves,gabberGalilMove,shearFst,shearSnd,lowerLevel]

def graph (k : ℕ) := dyadic torusMoves compatible_moves k

theorem graph_degree (k : ℕ) (v : (graph k).Node) : valency (graph k).ends v≤13 := by
  have room := (graph k).room v
  simp only [Fintype.card_fin] at room
  omega

theorem graph_expansion (k : ℕ) (S : Finset (graph k).Node) (half : 2*S.card≤Fintype.card (graph k).Node) :
    (3/25:ℝ)*S.card≤((cut (graph k).ends S).card:ℝ) := by
  have estimate := dyadic_expansion torusMoves compatible_moves k (a:=1/6) (by norm_num)
    (gabberGalil_cut (2^k)) S half
  norm_num at estimate
  exact estimate

theorem graph_orders (m : ℕ) (hm : 0 < m) : ∃ k,m≤Fintype.card (graph k).Node ∧ Fintype.card (graph k).Node≤5*m :=
  order_interval torusMoves compatible_moves m hm

def Path {V E : Type*} (ends : E→V×V) := Relation.EqvGen (fun x y => ∃ e,ends e=(x,y))

/-- A positive edge expansion lower bound on all small cuts gives a path
between each pair of vertices, including in finite multigraphs with loops. -/
theorem connected_of_expansion {V E : Type*} [Fintype V] [Fintype E] (ends : E→V×V) {a : ℝ}
    (ap : 0 < a) (expands : ∀ S : Finset V,2*S.card≤Fintype.card V → a*S.card≤((cut ends S).card:ℝ))
    (u v : V) : Path ends u v := by
  let S := univ.filter (Path ends u)
  let T := univ\S
  have memS (x : V) : x∈S ↔ Path ends u x := by simp [S]
  have same (e : E) : (ends e).1∈S ↔ (ends e).2∈S := by
    rw [memS,memS]
    have h : Path ends (ends e).1 (ends e).2 := .rel _ _ ⟨e,rfl⟩
    exact ⟨fun p => .trans _ _ _ p h,fun p => .trans _ _ _ p (.symm _ _ h)⟩
  have emptyS : cut ends S=∅ := by
    ext e;simp [cut,cross,same]
  have emptyT : cut ends T=∅ := by
    ext e;simp [cut,cross,T,same]
  have vanish (W : Finset V) (empty : cut ends W=∅) (half : 2*W.card≤Fintype.card V) : W.card=0 := by
    have h := expands W half
    rw [empty,card_empty,Nat.cast_zero] at h
    have hz : (W.card:ℝ)≤0 := nonpos_of_mul_nonpos_right h ap
    exact Nat.le_zero.mp (by exact_mod_cast hz)
  have total : T.card+S.card=Fintype.card V := by simpa [T] using card_sdiff_add_card_eq_card (subset_univ S)
  by_contra out
  have sp := card_pos.mpr ⟨u,(memS u).mpr (.refl _)⟩
  have tp : 0<T.card := card_pos.mpr ⟨v,mem_sdiff.mpr ⟨mem_univ _,fun hv => out ((memS v).mp hv)⟩⟩
  by_cases half : 2*S.card≤Fintype.card V
  · have := vanish S emptyS half;omega
  · have := vanish T emptyT (by omega);omega

theorem graph_connected (k : ℕ) (u v : (graph k).Node) : Path (graph k).ends u v :=
  connected_of_expansion _ (by norm_num : (0:ℝ)<3/25) (graph_expansion k) u v

end DesignThresholds.PartiteBox.Tower
