module

public import DesignThresholds.DenseStage
public import DesignThresholds.PartiteListMove

@[expose] public section

/-! Successive type corrections use a fixed unsigned list. Its only
nonuniform contribution to the load on a face is the original capacity
on that same face. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset PartiteBox
open scoped Classical
variable {ι V : Type} [Fintype ι] [Fintype V]

def denseError (q r : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j+1, B => spill r B+2*crossBudget q r B+denseError q r j (B+crossBudget q r B)

theorem project_bounded (y : (ι→V)→ℤ) (L : (ι→V)→ℕ) (bound : ∀ b,|y b|≤L b)
    (J : Finset ι) (u : J→V) : |project J y u|≤project J L u := by
  unfold project
  rw [Nat.cast_sum]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun v _ => bound v)

theorem dense_run (k r : ℕ) (size : 2≤Fintype.card (Tower.graph k).Node)
    (todo : Finset (Finset ι)) (ranks : ∀ J∈todo,J.card=r) (B : ℕ)
    (C : Rows ι (Tower.graph k).Node ℕ) (lines : ∀ J : Finset ι,J.card=r → lineBound (C J) B) :
    ∃ L : (ι→(Tower.graph k).Node)→ℕ,
      (∀ J : Finset ι,J.card=r → ∀ u, project J L u≤(if J∈todo then C J u else 0)+denseError (Fintype.card ι) r todo.card B) ∧
      ∀ x : Rows ι (Tower.graph k).Node ℤ,Compatible r x → (∀ J∈todo,∀ u,|x J u|≤C J u) →
        (∀ J : Finset ι,J.card=r → J∉todo → ∀ u,x J u=0) →
        ∃ y : (ι→(Tower.graph k).Node)→ℤ,(∀ b,|y b|≤L b) ∧ ∀ J : Finset ι,J.card=r → ∀ u,project J y u=x J u := by
  induction todo using Finset.induction_on generalizing B C with
  | empty =>
    refine ⟨0,?_,?_⟩
    · simp [project,denseError]
    · intro x _ _ zero; refine ⟨0,by simp,?_⟩
      intro J hj u; simp [project,zero J hj (notMem_empty _) u]
  | @insert I tail new ih =>
    let q := Fintype.card ι
    let M := crossBudget q r B
    let D := univ.filter (fun J : Finset ι => J.card=r ∧ J∉insert I tail)
    have ri := ranks I (mem_insert_self ..)
    have hd (J) (h : J∈D) := (mem_filter.mp h).2
    obtain ⟨A,own,other,step⟩ := dense_stage k r I D ri (fun J h => (hd J h).1)
      (fun h => (hd I h).2 (mem_insert_self ..)) size (C I) B (lines I ri)
    let cap (J : Finset ι) (u : J→(Tower.graph k).Node) := C J u+M
    obtain ⟨L,load,finish⟩ := ih (fun J h => ranks J (mem_insert_of_mem h)) (B+M) cap
      (fun J hj => line_increase (C J) (lines J hj) M)
    refine ⟨A+L,?_,?_⟩
    · intro J hj u
      rw [project_add,card_insert_of_notMem new]
      have later := load J hj u
      change project J A u+project J L u≤(if J∈insert I tail then C J u else 0)+(spill r B+2*M+denseError q r tail.card (B+M))
      change project J L u≤(if J∈tail then cap J u else 0)+denseError q r tail.card (B+M) at later
      by_cases ji : J=I
      · subst J
        have h := own u
        simp only [new,if_false,zero_add] at later
        simp only [mem_insert_self,if_true]
        omega
      · have h : project J A u≤M := other J hj ji u
        by_cases jt : J∈tail <;> simp [jt,ji,cap] at later ⊢ <;> omega
    · intro x balanced bound zero
      obtain ⟨a,small,matched,untouched⟩ := step x balanced (fun J h => zero J (hd J h).1 (hd J h).2)
        (bound I (mem_insert_self ..))
      let x' (J : Finset ι) (u : J→(Tower.graph k).Node) := x J u-project J a u
      have remain (J) (hj : J∈tail) (u) : |x' J u|≤cap J u := by
        have rank := ranks J (mem_insert_of_mem hj)
        have off : J≠I := fun h => new (h ▸ hj)
        have b := bound J (mem_insert_of_mem hj) u
        have c := (project_bounded a A small J u).trans (Nat.cast_le (α:=ℤ).mpr (other J rank off u))
        have tri : |x J u-project J a u|≤|x J u|+|project J a u| := by simpa using abs_sub_le (x J u) 0 (project J a u)
        simpa [x',cap,M,q] using tri.trans (add_le_add b c)
      have solved (J : Finset ι) (hj : J.card=r) (out : J∉tail) (u) : x' J u=0 := by
        by_cases eq : J=I
        · subst J;simp [x',matched]
        · have h : J∉insert I tail := by simp [eq,out]
          simp [x',zero J hj h,untouched J (mem_filter.mpr ⟨mem_univ _,hj,h⟩)]
      obtain ⟨z,sz,endEq⟩ := finish x' (compatible_sub balanced (compatible_project r a)) remain solved
      refine ⟨a+z,?_,?_⟩
      · intro b;simpa using (abs_add_le (a b) (z b)).trans (add_le_add (small b) (sz b))
      · intro J hj u;rw [project_add,endEq J hj u];dsimp [x'];ring

end DesignThresholds.PartiteList
