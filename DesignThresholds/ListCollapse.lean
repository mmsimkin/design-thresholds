module

public import DesignThresholds.SparseListTheorem
public import DesignThresholds.ArcLoads

@[expose] public section

/-! Map a completed filling list back to its original alphabet, controlling
multiplicities throughout the pushforward. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset
open scoped Classical
variable {ι V F : Type} [Fintype ι] [Fintype V] [Fintype F]

theorem collapse_fills (r : ℕ) (C : Rows ι V ℕ) (L : (ι→V⊕F)→ℕ) (f : F→V)
    (fill : Fills r (pushRows (fun _ => Sum.inl) C) L) :
    Fills r C (pushBlocks (fun _ => Sum.elim id f) L) := by
  intro x balance cap
  let emb (_ : ι) := (Sum.inl : V → V⊕F)
  let fold (_ : ι) := Sum.elim id f
  obtain ⟨y,ybound,yfill⟩ := fill (pushRows emb x) (compatible_push emb balance) (signed_push emb x C cap)
  refine ⟨pushBlocks fold y,fun w => ?_,fun I sz u => ?_⟩
  · unfold pushBlocks fiberSum
    rw [Nat.cast_sum]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun t _ => ybound t)
  · rw [project_push]
    change fiberSum (mapTuple fold I) (project I y) u = _
    rw [show project I y=pushRows emb x I from funext (yfill I sz)]
    change pushRows fold (pushRows emb x) I u=_
    rw [push_comp]
    exact push_untouched _ _ I (fun _ _ => rfl) u

theorem collapse_degree (k b : ℕ) (f : F→V) (fib : ∀ v,(univ.filter (f · = v)).card≤b)
    {L : (ι→V⊕F)→ℕ} {H : ℝ} (nn : 0≤H) (cap : ListDegree k L H) :
    ListDegree k (pushBlocks (fun _ => Sum.elim id f) L) ((b+1:ℕ)^k*H) := by
  intro S sz u
  rw [project_push]
  have fibers (_ : ι) (v : V) : (univ.filter (fun a => Sum.elim id f a=v)).card ≤ b+1 := by
    rw [PartiteBox.fiber_sum_type]
    have one : (univ.filter (fun a : V => id a=v)).card ≤ 1 := fiber_one (Function.Embedding.refl V) v
    have capf := fib v
    omega
  change ((fiberSum (mapTuple (fun _ => Sum.elim id f) S) (project S L) u:ℕ):ℝ) ≤ _
  have room := tuple_fibers (fun _ : ι => Sum.elim id f) (b+1) fibers S u
  rw [sz] at room
  simpa only [Nat.cast_pow] using fiber_bound _ u _ _ nn room (cap S sz)

/-- Exactly Dn fresh slots can be folded onto the n originals with at most
D fresh preimages at each label, in addition to that original label itself. -/
theorem collapse_list (r D n : ℕ) (dp : 0<D) (cv : Fintype.card V=n) [Nonempty V] (C : Rows ι V ℕ)
    (L : (ι → V⊕Fin (D*n)) → ℕ) {H P : ℝ} (nn : 0≤H) (np : 0≤P)
    (fill : Fills r (pushRows (fun _ => Sum.inl) C) L) (ridge : ListDegree (r-1) L H)
    (peak : ListDegree r L P) :
    ∃ L' : (ι→V)→ℕ, Fills r C L' ∧ ListDegree (r-1) L' ((D+1:ℕ)^(r-1)*H) ∧
      ListDegree r L' ((D+1:ℕ)^r*P) := by
  obtain ⟨f,_,fib⟩ := parent_partition (A := V) (V := Fin (D*n)) D
    (by simpa [cv] using Nat.le_mul_of_pos_left n dp) (by simp [cv])
  exact ⟨_,collapse_fills r C L f fill,collapse_degree _ D f fib nn ridge,collapse_degree _ D f fib np peak⟩

end DesignThresholds.PartiteList
