module

public import DesignThresholds.PartiteCompression

@[expose] public section

/-! Exact row counts after adjoining a current or parent label to each link
block. Each projection in the remaining parts uses the same embedding for all
links. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset
open scoped Classical
variable {ι V W U : Type*} [Fintype ι] [Fintype V] [Fintype W] [Fintype U]

def pairList (i : ι) (root : V ↪ W) (parent : W→W) (embed : Other i → U ↪ W)
    (L : V → (Other i→U)→ℕ) :=
  moveList i parent (rootLists root (fun a => pushBlocks (fun j => (embed j : U→W)) (L a)))

theorem project_root (i : ι) (root : V ↪ W) (L : V → (Other i→W)→ℕ)
    (S : Finset (Other i)) (u : S→W) (w : W) :
    project S (rootLists root L w) u = fiberSum root (fun a => project S (L a) u) w := by
  by_cases inside : w∈Set.range root
  · obtain ⟨a,rfl⟩ := inside
    have eq : rootLists root L (root a) = L a := funext fun _ => fiber_image _ root.injective _ _
    rw [eq,fiber_image _ root.injective]
  · have eq : rootLists root L w = 0 := funext fun _ => fiber_miss _ _ _ inside
    rw [eq,fiber_miss _ _ _ inside];simp [project]

def embeddedLoad (i : ι) (embed : Other i → U ↪ W) (L : V → (Other i→U)→ℕ)
    (S : Finset (Other i)) (u : S→W) (a : V) :=
  project S (pushBlocks (fun j => (embed j : U→W)) (L a)) u

theorem on_pair (i : ι) (root : V ↪ W) (parent : W→W) (embed : Other i → U ↪ W)
    (L : V → (Other i→U)→ℕ) (S : Finset (Other i)) (a : W) (u : S→W) :
    project (upType i S) (pairList i root parent embed L) ((upEquiv i S).symm (a,u)) =
       fiberSum root (embeddedLoad i embed L S u) a +
       fiberSum (parent ∘ root) (embeddedLoad i embed L S u) a := by
  rw [pairList,on_move]
  simp only [project_root]
  congr 1
  exact fiber_comp root parent (embeddedLoad i embed L S u) a

theorem off_pair (i : ι) (root : V ↪ W) (parent : W→W) (embed : Other i → U ↪ W)
    (L : V → (Other i→U)→ℕ) (S : Finset (Other i)) (u : offType i S→W) :
    project (offType i S) (pairList i root parent embed L) u =
       2*∑ a, embeddedLoad i embed L S (offAssign i S u) a := by
  rw [pairList,off_move]
  simp only [project_root]
  congr 1
  unfold fiberSum
  exact sum_fiberwise _ _ _

theorem off_down {i : ι} {S : Finset ι} (out : i ∉ S) : offType i (downType i S) = S := by
  ext j
  constructor
  · intro h;obtain ⟨k,hk,rfl⟩ := mem_map.mp h;exact (mem_filter.mp hk).2
  · intro h;exact mem_map.mpr ⟨⟨j, fun eq => out (eq ▸ h)⟩, mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem fiber_bound {A B : Type*} [Fintype A] [DecidableEq B] (f : A→B) (x : B) (g : A→ℕ)
    (b : ℕ) {H : ℝ} (nn : 0 ≤ H) (room : (univ.filter (f · = x)).card ≤ b)
    (peaks : ∀ a, (g a:ℝ) ≤ H) : ((fiberSum f g x:ℕ):ℝ) ≤ b*H := by
  unfold fiberSum
  rw [Nat.cast_sum]
  refine (sum_le_sum (fun a _ => peaks a)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr room) nn

theorem fiber_one {A B : Type*} [Fintype A] [DecidableEq B] (f : A↪B) (x : B) :
    (univ.filter (fun a => f a = x)).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  exact f.injective ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)

theorem pair_degree (i : ι) (root : V ↪ W) (parent : W→W) (embed : Other i → U ↪ W)
    (L : V → (Other i→U)→ℕ) {k b : ℕ} {H M : ℝ} (hp : 0≤H) (mp : 0≤M)
    (fibers : ∀ a, (univ.filter (fun v => parent (root v) = a)).card ≤ b)
    (on : ∀ a (S : Finset (Other i)), S.card+1=k → ∀ u, ((project S (L a) u:ℕ):ℝ) ≤ H)
    (off : ∀ S : Finset (Other i), S.card=k → ∀ u, ((∑ a,project S (L a) u:ℕ):ℝ) ≤ M)
    (T : Finset ι) (rank : T.card=k) (v : T→W) :
    ((project T (pairList i root parent embed L) v:ℕ):ℝ) ≤ (1+(b:ℝ))*H+2*M := by
  by_cases yes : i∈T
  · obtain ⟨S,rfl⟩ : ∃ S,T=upType i S := ⟨downType i T,(up_down yes).symm⟩
    obtain ⟨⟨a,u⟩,rfl⟩ := (upEquiv i S).symm.surjective v
    rw [on_pair,Nat.cast_add]
    have all (x : V) : ((embeddedLoad i embed L S u x:ℕ):ℝ) ≤ H := by
      by_cases present : u ∈ Set.range (mapTuple (fun j => (embed j : U→W)) S)
      · obtain ⟨w,rfl⟩ := present
        simpa only [embeddedLoad,embed_degree] using on x S ((up_card i S).symm.trans rank) w
      · rw [embeddedLoad,embed_miss (fun j => embed j) _ _ _ present,Nat.cast_zero];exact hp
    have one := fiber_bound root a _ 1 hp (fiber_one root a) all
    have more := fiber_bound (parent ∘ root) a _ b hp (fibers a) all
    push_cast at one
    linarith
  · obtain ⟨S,rfl⟩ : ∃ S,T=offType i S := ⟨downType i T,(off_down yes).symm⟩
    rw [off_pair,Nat.cast_mul,Nat.cast_ofNat]
    have all : ((∑ a, embeddedLoad i embed L S (offAssign i S v) a:ℕ):ℝ) ≤ M := by
      by_cases present : offAssign i S v ∈ Set.range (mapTuple (fun j => (embed j : U→W)) S)
      · obtain ⟨w,eq⟩ := present
        simp only [←eq,embeddedLoad,embed_degree]
        exact off S (by simpa [offType] using rank) w
      · simp only [embeddedLoad,fun a => embed_miss (fun j => embed j) (L a) S _ present,
          sum_const_zero,Nat.cast_zero]
        exact mp
    nlinarith only [all,mul_nonneg (by positivity : 0≤1+(b:ℝ)) hp]

end DesignThresholds.PartiteList
