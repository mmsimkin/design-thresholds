module

public import DesignThresholds.PartiteCompression
public import DesignThresholds.DenseList

@[expose] public section

/-! The terminal parent-only list. Its rank-one empty ridge and its zeros on
positive all-original prescriptions are included. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset PartiteBox
open scoped Classical
variable {ι V F : Type} [Fintype ι] [Fintype V] [Fintype F]

def parentEmb {A : Type} (e : A ↪ V) : A ↪ StageAlphabet V F :=
  (e.trans Function.Embedding.inl).trans Function.Embedding.inr

theorem terminal_parent (k s b : ℕ) (room : s<Fintype.card ι) (mpos : 2≤Fintype.card (Tower.graph k).Node)
    (C : Rows ι V ℕ) (f : V → (Tower.graph k).Node) (e : (Tower.graph k).Node ↪ V)
    (fibers : ∀ w, (univ.filter (f · = w)).card ≤ b)
    {H : ℕ} (peak : ∀ S : Finset ι, S.card=s+1 → ∀ u, C S u ≤ H)
    {R : ℝ} (nn : 0 ≤ R) (budget : (b:ℝ)^s*R ≤ Fintype.card (Tower.graph k).Node)
    (ridge : ∀ (T S : Finset ι) (h : S⊆T), T.card=s+1 → S.card=s → ∀ v, ((marginal h (C T) v:ℕ):ℝ) ≤ R) :
    ∃ L : (ι→StageAlphabet V F)→ℕ,
      Fills (s+1) (pushRows (fun j => (stageLabel (F := F) univ j : V → _))
        (pushRows (maskFold univ (e ∘ f)) C)) L ∧
      (∀ S : Finset ι, S.card=s+1 → ∀ v, project S L v ≤ b^(s+1)*H+denseConstant (Fintype.card ι) (s+1)) ∧
      (∀ S : Finset ι, S.card=s → ∀ v, project S L v ≤
        (1+denseConstant (Fintype.card ι) (s+1))*Fintype.card (Tower.graph k).Node) ∧
      (∀ S : Finset ι, S.Nonempty → ∀ v : S→V, project S L (fun j => .inl (v j)) = 0) := by
  let A := (Tower.graph k).Node
  let C' := pushRows (fun _ => f) C
  let E (_ : ι) := parentEmb (F := F) e
  have stable : ∀ (J K : Finset ι) (h : K⊆J), J.card=s+1 → K.card=s → ∀ u,
      marginal h (C' J) u ≤ Fintype.card A := by
    intro J K sub jr kr v
    exact_mod_cast (push_ridge (fun _ => f) (fun _ => fibers) C nn ridge sub jr kr v).trans budget
  obtain ⟨P,proper,faces,ridges⟩ := dense_list k s room mpos C' stable
  refine ⟨pushBlocks (fun i => (E i : A → StageAlphabet V F)) P,?_,?_,?_,?_⟩
  · have fill := embed_fills E _ _ proper
    rw [push_comp]
    change Fills _ (pushRows (fun j => (stageLabel univ j : V → StageAlphabet V F) ∘ maskFold univ (e ∘ f) j) C) _
    unfold C' at fill
    rw [push_comp] at fill
    convert fill using 2
    funext j a
    simp [E,parentEmb,stageLabel,maskFold]
  · intro S hs v
    by_cases inside : v ∈ Set.range (mapTuple (fun i => (E i : A → StageAlphabet V F)) S)
    · obtain ⟨w,rfl⟩ := inside
      rw [embed_degree]
      exact (faces S hs w).trans (Nat.add_le_add_right (push_peak (fun _ => f) (fun _ => fibers) C peak S hs w) _)
    · rw [embed_miss (fun j => E j) P S v inside];exact Nat.zero_le _
  · intro S hs v
    by_cases inside : v ∈ Set.range (mapTuple (fun i => (E i : A → StageAlphabet V F)) S)
    · obtain ⟨w,rfl⟩ := inside
      rw [embed_degree]
      exact ridges S hs w
    · rw [embed_miss (fun j => E j) P S v inside];exact Nat.zero_le _
  · intro S nonempty v
    apply embed_miss (fun j => E j)
    rintro ⟨u,eq⟩
    obtain ⟨j,hj⟩ := nonempty
    have := congrFun eq ⟨j,hj⟩
    cases this

end DesignThresholds.PartiteList
