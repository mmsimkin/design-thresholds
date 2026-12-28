module

public import DesignThresholds.SharedLinkLists

@[expose] public section

/-! The empty link in a rank-one parent move. A distinct pool marker belongs
to each old label, so an off-part singleton sees at most one link. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset
open scoped Classical
variable {ι V F R : Type*} [Fintype ι] [Fintype V] [Fintype F]

def emptyAssign {I V : Type*} : (∅ : Finset I)→V := fun j => (notMem_empty _ j.property).elim

def pointMass [Zero R] (b : ι→V) (c : R) (z : ι→V) := if z=b then c else 0

theorem point_project [AddCommMonoid R] (b : ι→V) (c : R) (S : Finset ι) (u : S→V) :
    project S (pointMass b c) u = if (fun j : S => b j.val) = u then c else 0 := by
  unfold project pointMass
  simp only [sum_filter]
  calc _ = (if (fun j : S => b j.val)=u then (if b=b then c else 0) else 0) := by
         apply sum_eq_single_of_mem b (mem_univ _)
         intro w _ h
         simp [h]
       _ = _ := by simp

def marker (e : V ↪ F) (a : V) (_ : ι) : V⊕F := .inr (e a)

def emptyList (C : Rows ι V ℕ) (b : ι→V⊕F) := pointMass b (C ∅ emptyAssign)

theorem empty_fills (C : Rows ι V ℕ) (b : ι→V⊕F) :
    Fills 0 (pushRows (fun _ => (Sum.inl : V → V⊕F)) C) (emptyList C b) := by
  intro x _ cap
  let u : (∅ : Finset ι) → V⊕F := emptyAssign
  have bound : |x ∅ u| ≤ C ∅ emptyAssign := by
    have target : u = mapTuple (fun _ => (Sum.inl : V → V⊕F)) ∅ emptyAssign := Subsingleton.elim ..
    have h := cap ∅ card_empty u
    have inj := tuple_injective (fun _ : ι => (Function.Embedding.inl : V ↪ V⊕F)) ∅
    have eq : pushRows (fun _ => (Sum.inl : V → V⊕F)) C ∅ u = C ∅ emptyAssign := by rw [target];exact fiber_image _ inj _ _
    rwa [eq] at h
  refine ⟨pointMass b (x ∅ u),?_,?_⟩
  · intro z;by_cases same : z=b <;> simp [emptyList,pointMass,same,bound]
  · intro S hs v
    obtain rfl := card_eq_zero.mp hs
    have eq : v=u := Subsingleton.elim ..
    rw [eq,point_project,ite_eq_left (Subsingleton.elim ..)]

theorem empty_link_lists (i : ι) (C : Rows ι V ℕ) (e : V ↪ F) {P M : ℝ} (pp : 0≤P)
    (cap : ∀ a, ((linkRows i a C ∅ emptyAssign:ℕ):ℝ) ≤ P)
    (mass : ((∑ a, linkRows i a C ∅ emptyAssign:ℕ):ℝ) ≤ M) :
    ∃ L : V → (Other i→V⊕F)→ℕ,
      (∀ a, SparseList 0 (linkRows i a C) (L a) P P) ∧
      (∀ S : Finset (Other i), S.card=0 → ∀ u, ((∑ a,project S (L a) u:ℕ):ℝ) ≤ M) ∧
      (∀ S : Finset (Other i), S.card=1 → ∀ u, ((∑ a,project S (L a) u:ℕ):ℝ) ≤ P) := by
  let w (a : V) := marker (ι := Other i) e a
  let L a := emptyList (linkRows i a C) (w a)
  have emptyRow (a : V) (u : (∅ : Finset (Other i)) → V⊕F) :
      project ∅ (L a) u = linkRows i a C ∅ emptyAssign := by
    rw [show L a = pointMass (w a) (linkRows i a C ∅ emptyAssign) from rfl,point_project,ite_eq_left (Subsingleton.elim ..)]
  have degree (a : V) : ListDegree 0 (L a) P := by
    intro S hs u
    obtain rfl := card_eq_zero.mp hs
    rw [emptyRow];exact cap a
  refine ⟨L,fun a => ⟨empty_fills _ _,degree a,degree a,?_,?_⟩,?_,?_⟩
  · intro S hs u
    obtain rfl := card_eq_zero.mp hs
    rw [emptyRow,show u=emptyAssign from Subsingleton.elim ..]
  · intro S hs u
    obtain ⟨j,hj⟩ := card_pos.mp hs
    rw [show L a = pointMass (w a) _ from rfl,point_project,ite_eq_right]
    intro eq
    have h := congrFun eq ⟨j,hj⟩
    cases h
  · intro S hs u
    obtain rfl := card_eq_zero.mp hs
    simpa only [emptyRow] using mass
  · intro S hs u
    obtain ⟨j,hj⟩ := card_pos.mp (by omega : 0<S.card)
    let fit (a : V) := (fun t : S => w a t.val) = u
    by_cases present : ∃ a, fit a
    · obtain ⟨a,ha⟩ := present
      have other (v : V) (ne : v≠a) : ¬fit v := by
        intro hv
        have eq := congrFun (hv.trans ha.symm) ⟨j,hj⟩
        exact ne (e.injective (Sum.inr.inj eq))
      have eq : (∑ v, project S (L v) u) = project S (L a) u := by
        apply sum_eq_single_of_mem a (mem_univ _)
        intro v _ ne
        rw [show L v = pointMass (w v) _ from rfl,point_project,ite_eq_right (other v ne)]
      rw [eq,show L a = pointMass (w a) _ from rfl,point_project,ite_eq_left ha]
      exact cap a
    · have all (a : V) : project S (L a) u = 0 := by
        rw [show L a = pointMass (w a) _ from rfl,point_project,ite_eq_right (fun h => present ⟨a,h⟩)]
      simpa only [all,sum_const_zero,Nat.cast_zero] using pp

end DesignThresholds.PartiteList
