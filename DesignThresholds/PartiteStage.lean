module

public import DesignThresholds.PartiteMoveLoads

@[expose] public section

/-! One parent move in a common enlarged alphabet, with encodings depending on
the part. Only encoded current roots acquire link lists. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset
open scoped Classical
variable {ι V W U R : Type*} [Fintype ι] [Fintype V] [Fintype W] [Fintype U]

omit [Fintype ι] [Fintype U] in
theorem push_comp [AddCommMonoid R] (f : ι → V → W) (g : ι → W → U) (C : Rows ι V R) :
    pushRows g (pushRows f C) = pushRows (fun i => g i ∘ f i) C := by
  funext S u
  exact fiber_comp _ _ _ _

omit [Fintype ι] [Fintype V] [Fintype W] in
private theorem map_up (f : ι → V → W) (i : ι) (S : Finset (Other i)) (a : V) (v : S → V) :
    mapTuple f (upType i S) ((upEquiv i S).symm (a,v)) =
      (upEquiv i S).symm (f i a,mapTuple (fun j : Other i => f j) S v) := by
  funext j;by_cases h : j.val = i <;> simp [upEquiv,mapTuple,h]

omit [Fintype ι] [Fintype W] in
theorem link_push [AddCommMonoid R] (f : ι → V → W) (i : ι) (C : Rows ι V R)
    (a : W) (S : Finset (Other i)) (u : S → W) :
    linkRows i a (pushRows f C) S u = fiberSum (f i)
      (fun v => pushRows (fun j : Other i => f j) (linkRows i v C) S u) a := by
  let eq := upEquiv (V := V) i S
  let t (p : V × (S → V)) := if f i p.1=a ∧ mapTuple (fun j : Other i => f j) S p.2=u
      then C (upType i S) (eq.symm p) else 0
  unfold linkRows pushRows fiberSum
  simp only [sum_filter]
  calc _ = ∑ p, t p := by
         apply Fintype.sum_equiv eq
         intro v
         obtain ⟨⟨x,v⟩,rfl⟩ := eq.symm.surjective v
         simp only [eq,map_up,Equiv.apply_symm_apply,Equiv.apply_eq_iff_eq,Prod.mk.injEq,t]
       _ = _ := by
         rw [Fintype.sum_prod_type]
         apply sum_congr rfl
         intro v _
         by_cases hit : f i v=a
         · simp [t,eq,hit]
           exact sum_congr (by ext; simp) fun w _ => by
             by_cases hw : mapTuple (fun j : Other i => f j) S w = u <;> simp only [hw,ite_true,ite_false]
         · simp [t,hit]

theorem fills_zero (r : ℕ) : Fills (ι := ι) (V := V) r 0 0 := by
  intro x _ bound
  refine ⟨0,by simp,fun I hI v => ?_⟩
  have h := bound I hI v
  simpa [project] using (abs_nonpos_iff.mp (by simpa using h : |x I v| ≤ 0)).symm

def rootLists (e : V ↪ W) {B : Type*} (L : V → B → ℕ) (a : W) (b : B) :=
  fiberSum e (fun v => L v b) a

theorem stage_link_fills (i : ι) (e : ι → V ↪ W) (r : ℕ) (C : Rows ι V ℕ)
    (L : V → (Other i → W) → ℕ)
    (installed : ∀ a, Fills r (pushRows (fun j : Other i => (e j : V → W)) (linkRows i a C)) (L a))
    (w : W) :
    Fills r (linkRows i w (pushRows (fun i => (e i : V → W)) C)) (rootLists (e i) L w) := by
  by_cases here : w ∈ Set.range (e i)
  · obtain ⟨a,rfl⟩ := here
    convert installed a using 1
    · funext S u
      rw [link_push,fiber_image _ (e i).injective]
    · funext b;exact fiber_image _ (e i).injective _ _
  · convert (fills_zero r (ι := Other i) (V := W)) using 1
    · funext S u;rw [link_push];exact fiber_miss _ _ _ here
    · funext b;exact fiber_miss _ _ _ here

theorem embedded_step (i : ι) {r : ℕ} (before after : ι → V ↪ W) (p : V → V) (P : W → W)
    (parents : ∀ a, P (before i a) = after i (p a)) (rest : ∀ j, j ≠ i → before j = after j)
    (C : Rows ι V ℕ) (L : V → (Other i → W) → ℕ)
    (installed : ∀ a, Fills r (pushRows (fun j : Other i => (before j : V → W)) (linkRows i a C)) (L a))
    (later : (ι → W) → ℕ)
    (afterFills : Fills (r+1) (pushRows (fun j => (after j : V → W)) (pushRows (parentMap i p) C)) later) :
    Fills (r+1) (pushRows (fun j => (before j : V → W)) C)
      (moveList i P (rootLists (before i) L) + later) := by
  apply fill_step i P _ _ (stage_link_fills i before r C L installed)
  rw [push_comp] at afterFills ⊢
  convert afterFills using 2
  funext j a
  by_cases eq : j=i
  · subst j;simpa [parentMap] using parents a
  · simp [parentMap,eq,rest j eq]

end DesignThresholds.PartiteList
