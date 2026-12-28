module

public import DesignThresholds.TensorRelations
public import DesignThresholds.TensorPaths

@[expose] public section

/-! Local action of the relation annihilator on a single path expansion. -/
noncomputable section
namespace DesignThresholds.PartiteBox.Tensor.Relations
open Finset Matrix
open scoped Classical
variable {ι V E J : Type*} [Fintype ι] [Fintype V] [Fintype E] [Fintype J]
  {earlier : Finset (Finset ι)} {ends : E → V × V} {base : V} {b : ℕ}

def extend (g : Column V E earlier → ℝ) (c : ι → E ⊕ V) : ℝ :=
  if h : Admissible earlier (axes c) then g ⟨c,h⟩ else 0

omit [Fintype V] [Fintype E] in
@[simp] theorem extend_col (g : Column V E earlier → ℝ) (c : Column V E earlier) :
    extend g c.val = g c := by simp [extend,c.property]

def push (P : Paths ends base) (c d : E ⊕ V) : ℝ :=
  ∑ v, (entry ends v c:ℝ) * (P.coeff v d:ℝ)

theorem push_edge (P : Paths ends base) (e : E) (d : E ⊕ V) :
    push P (.inl e) d = (P.coeff (ends e).2 d : ℝ) - (P.coeff (ends e).1 d : ℝ) := by
  simp [push,entry,Int.cast_ite,sub_mul,ite_mul,sum_sub_distrib]

theorem push_vertex (P : Paths ends base) (u : V) (d : E ⊕ V) :
    push P (.inr u) d = (P.coeff u d : ℝ) := by simp [push,entry,Int.cast_ite,ite_mul]

private theorem path_test (P : Paths ends base) (u : V) (g : V → ℝ) :
    ∑ e, (P.flow u e:ℝ) * (g (ends e).2 - g (ends e).1) = g u - g base := by
  have eval (e : E) : g (ends e).2 - g (ends e).1 = ∑ v, (entry ends v (.inl e):ℝ)*g v := by
    simp [entry,Int.cast_ite,sub_mul,ite_mul,sum_sub_distrib]
  simp_rw [eval, mul_sum]
  rw [sum_comm]
  have term (v : V) : ∑ e, (P.flow u e:ℝ) * ((entry ends v (.inl e):ℝ)*g v) =
      ((if u=v then 1 else 0)-(if base=v then 1 else 0)) * g v := by
    simp_rw [mul_left_comm (P.flow u _:ℝ), ← mul_assoc, ← sum_mul]
    congr 1
    exact_mod_cast P.boundary u v
  simp_rw [term,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib]
  simp

private theorem cancel_cycles (cycles : Tower.CycleFamily ends J b) (g : Column V E earlier → ℝ)
    (ann : vecMul g (realMatrix (relation cycles)) = 0) (s : EdgeSlot V E earlier)
    (z : E → ℝ) (circ : Tower.Circulation ends z) :
    ∑ e, z e * g (edgeAt s e) = 0 := by
  have van (j : J) : ∑ e, (cycles.entry e j : ℝ) * g (edgeAt s e) = 0 := by
    have eq := congrFun ann (.inl (s,j))
    change (∑ c, g c * ((∑ e, if edgeAt s e = c then cycles.entry e j else 0):ℤ)) = (0:ℝ) at eq
    simp only [Int.cast_sum,Int.cast_ite,Int.cast_zero,mul_sum,mul_ite,mul_zero] at eq
    rw [sum_comm] at eq
    simpa only [Fintype.sum_ite_eq, mul_comm] using eq
  obtain ⟨a,ha⟩ := cycles.span z circ
  simp_rw [← ha, sum_mul]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  simp_rw [mul_right_comm _ (a j), ← sum_mul, van, zero_mul]

private theorem edge_test (cycles : Tower.CycleFamily ends J b) (P : Paths ends base)
    (g : Column V E earlier → ℝ) (ann : vecMul g (realMatrix (relation cycles)) = 0)
    (s : EdgeSlot V E earlier) (e : E) :
    g (edgeAt s e) = ∑ t, ((P.flow (ends e).2 t:ℝ) - (P.flow (ends e).1 t:ℝ)) * g (edgeAt s t) := by
  let z (t : E) : ℝ := (if e=t then 1 else 0) - ((P.flow (ends e).2 t:ℝ) - (P.flow (ends e).1 t:ℝ))
  have circ : Tower.Circulation ends z := by
    intro f
    simp only [z,sub_mul,sum_sub_distrib,ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq,path_test]
    ring
  have eq := cancel_cycles cycles g ann s z circ
  simp only [z,sub_mul,sum_sub_distrib,ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq] at eq ⊢
  linarith

private theorem endpoint_test (cycles : Tower.CycleFamily ends J b)
    (g : Column V E earlier → ℝ) (ann : vecMul g (realMatrix (relation cycles)) = 0)
    (s : VertexSlot V E earlier) (e : E) :
    g (edgeAt (widen s) e) = g (vertexAt s (ends e).2) - g (vertexAt s (ends e).1) := by
  have eq := congrFun ann (.inr (s,e))
  simp only [vecMul,dotProduct,realMatrix,Matrix.map_apply,relation,Int.cast_add,Int.cast_sub,
    Int.cast_ite,Int.cast_one,Int.cast_zero,mul_add,mul_sub,mul_ite,mul_one,mul_zero,
    sum_add_distrib,sum_sub_distrib,Fintype.sum_ite_eq,Pi.zero_apply] at eq
  linarith

/-- One axis of the canonical path expansion for annihilating statistics. -/
theorem local_normal (cycles : Tower.CycleFamily ends J b) (P : Paths ends base)
    (g : Column V E earlier → ℝ) (ann : vecMul g (realMatrix (relation cycles)) = 0)
    (c : ι → E ⊕ V) (hc : Admissible earlier (axes c)) (i : ι) :
    extend g c = ∑ d, push P (c i) d * extend g (Function.update c i d) := by
  rw [Fintype.sum_sum_type]
  rcases hi : c i with e | u
  · let s : EdgeSlot V E earlier := ⟨(i,c),hc.mono (subset_insert ..)⟩
    have old : (edgeAt s e).val = c := by change Function.update c i _ = c; rw [←hi,Function.update_eq_self]
    conv_lhs => rw [←old,extend_col]
    have each (t : E) : extend g (Function.update c i (.inl t)) = g (edgeAt s t) :=
      extend_col g (edgeAt s t)
    simpa only [push_edge,Paths.coeff,sub_self,zero_mul,sum_const_zero,add_zero,each] using
      edge_test cycles P g ann s e
  · have ax : (axes c).erase i = axes c := erase_eq_of_notMem (by simp [axes, hi])
    let s : VertexSlot V E earlier := ⟨(i,c),by change Admissible earlier ((axes c).erase i); rwa [ax]⟩
    have old : (vertexAt s u).val = c := by change Function.update c i _ = c; rw [←hi,Function.update_eq_self]
    conv_lhs => rw [←old,extend_col]
    have eachE (e : E) : extend g (Function.update c i (.inl e)) = g (edgeAt (widen s) e) :=
      extend_col g (edgeAt (widen s) e)
    have eachV (v : V) : extend g (Function.update c i (.inr v)) = g (vertexAt s v) :=
      extend_col g (vertexAt s v)
    simp only [push_vertex,Paths.coeff,Int.cast_ite,Int.cast_one,Int.cast_zero,ite_mul,one_mul,
      zero_mul,Fintype.sum_ite_eq',eachE,eachV]
    simp_rw [endpoint_test cycles g ann s]
    rw [path_test P u (fun v => g (vertexAt s v))]
    ring

/-- A nonzero path coefficient cannot lose a difference coordinate. -/
theorem kept (P : Paths ends base) {c : ι → E ⊕ V} {i : ι} {d : E ⊕ V}
    (hc : Admissible earlier (axes c)) (nonzero : push P (c i) d ≠ 0) :
    Admissible earlier (axes (Function.update c i d)) := by
  cases d with
  | inl e => rw [axes_edge]; exact hc.mono (subset_insert ..)
  | inr u =>
    rw [axes_vertex]
    rcases hi : c i with e | w
    · simp [push_edge,hi,Paths.coeff] at nonzero
    · rwa [erase_eq_of_notMem (by simp [axes,hi])]

end DesignThresholds.PartiteBox.Tensor.Relations

/-! Tensor product of coordinate substitutions which stay in a hereditary
domain whenever their coefficient is nonzero. -/
namespace DesignThresholds.PartiteBox.Tensor
open Finset
open scoped Classical
variable {ι W : Type*} [Fintype ι] [Fintype W]

theorem reproduce (K : W → W → ℝ) (good : (ι → W) → Prop) (g : (ι → W) → ℝ)
    (keep : ∀ c, good c → ∀ i d, K (c i) d ≠ 0 → good (Function.update c i d))
    (axis : ∀ c, good c → ∀ i, g c = ∑ d, K (c i) d * g (Function.update c i d))
    (c : ι → W) (hc : good c) :
    g c = ∑ d : ι → W, (∏ j, K (c j) (d j)) * g d := by
  let M (S : Finset ι) (u v : ι → W) (j : ι) :=
    if j∈S then K (u j) (v j) else (if u j = v j then 1 else 0)
  have all (S : Finset ι) : ∀ u, good u →
      g u = ∑ v : ι → W, (∏ j, M S u v j) * g v := by
    induction S using Finset.induction_on with
    | empty =>
      intro u _
      simp [M,Fintype.prod_ite_zero,← funext_iff,ite_mul]
    | @insert i S hi ih =>
      intro u hu
      have first := axis u hu i
      have sub (d : W) : K (u i) d * g (Function.update u i d) =
          K (u i) d * ∑ v : ι → W, (∏ j, M S (Function.update u i d) v j) * g v := by
        by_cases h : K (u i) d = 0
        · simp [h]
        · rw [← ih _ (keep u hu i d h)]
      simp_rw [sub, mul_sum] at first
      rw [sum_comm] at first
      refine first.trans (sum_congr rfl fun v _ => ?_)
      let rest := ∏ j ∈ univ.erase i, M S u v j
      have drop (d : W) : ∏ j, M S (Function.update u i d) v j =
          (if d = v i then (1:ℝ) else 0) * rest := by
        rw [← mul_prod_erase univ _ (mem_univ i)]
        have same : ∏ j ∈ univ.erase i, M S (Function.update u i d) v j = rest := by
          exact prod_congr rfl fun j hj => by simp [M,Function.update_of_ne (mem_erase.mp hj).1]
        rw [same]
        simp [M,hi]
      have add : ∏ j, M (insert i S) u v j = K (u i) (v i) * rest := by
        rw [← mul_prod_erase univ _ (mem_univ i)]
        have same : ∏ j ∈ univ.erase i, M (insert i S) u v j = rest := by
          exact prod_congr rfl fun j hj => by simp [M,(mem_erase.mp hj).1]
        rw [same]
        simp [M]
      simp_rw [drop]
      simp only [ite_mul,one_mul,zero_mul,mul_ite,mul_zero,Fintype.sum_ite_eq',add]
      ring
  simpa [M] using all univ c hc

end DesignThresholds.PartiteBox.Tensor
