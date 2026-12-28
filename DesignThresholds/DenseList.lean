module

public import DesignThresholds.DenseRun
public import DesignThresholds.RidgeLines

@[expose] public section

/-! Appendix A, Lemma 13. A single filling list for all balanced integer
targets at the given capacities, on the unaltered graph labels. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset PartiteBox
open scoped Classical
variable {ι : Type} [Fintype ι]

def denseConstant (q r : ℕ) := denseError q r (q.choose r) 1

/-- Uniform ridge and face multiplicities. The constructive placement
estimate gives an additive constant on each face, independent of the
order and the maximum capacity. -/
theorem dense_list (k s : ℕ) (room : s<Fintype.card ι) (size : 2≤Fintype.card (Tower.graph k).Node)
    (C : Rows ι (Tower.graph k).Node ℕ)
    (ridge : ∀ (J K : Finset ι) (h : K⊆J),J.card=s+1 → K.card=s → ∀ u,marginal h (C J) u≤Fintype.card (Tower.graph k).Node) :
    ∃ L : (ι→(Tower.graph k).Node)→ℕ, Fills (s+1) C L ∧
      (∀ (J : Finset ι),J.card=s+1 → ∀ u,project J L u≤C J u+denseConstant (Fintype.card ι) (s+1)) ∧
      ∀ (K : Finset ι),K.card=s → ∀ u,project K L u≤(1+denseConstant (Fintype.card ι) (s+1))*Fintype.card (Tower.graph k).Node := by
  letI : Nonempty (Tower.graph k).Node := ⟨(Tower.graph k).top 0⟩
  let types := (univ : Finset ι).powersetCard (s+1)
  have active (I : Finset ι) : I∈types ↔ I.card=s+1 := by simp [types]
  have card : types.card=(Fintype.card ι).choose (s+1) := by simp [types]
  have line (J : Finset ι) (hj : J.card=s+1) : lineBound (C J) 1 :=
    lines_of_ridges C (fun T K h ht hk u => by simpa using ridge T K h ht hk u) J hj
  obtain ⟨L,loads,solve⟩ := dense_run k (s+1) size types (fun J hj => (active J).mp hj) 1 C line
  have upper (J : Finset ι) (hj : J.card=s+1) (u) : project J L u≤C J u+denseConstant (Fintype.card ι) (s+1) := by
    simpa only [(active J).mpr hj,if_true,card,denseConstant] using loads J hj u
  refine ⟨L,?_,upper,?_⟩
  · intro x bal lim
    exact solve x bal (fun J hj => lim J ((active J).mp hj)) (fun J hj miss => (miss ((active J).mpr hj)).elim)
  · apply ridges_of_lines room L
    intro J hj i w
    have budget := line_increase (C J) (line J hj) (denseConstant (Fintype.card ι) (s+1)) i w
    exact (sum_le_sum fun v _ => upper J hj v).trans budget

end DesignThresholds.PartiteList
