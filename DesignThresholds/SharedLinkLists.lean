module

public import DesignThresholds.PartiteLinkMass

@[expose] public section

/-! Link lists installed in a common pool. All degree statements concern
the realised lists simultaneously over prescriptions. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset
open scoped Classical
variable {ι V F : Type*} [Fintype ι] [Fintype V] [Fintype F]

def ListDegree (k : ℕ) (L : (ι→V)→ℕ) (H : ℝ) := ∀ S : Finset ι, S.card=k → ∀ u, ((project S L u:ℕ):ℝ) ≤ H

structure SparseList (r : ℕ) (C : Rows ι V ℕ) (L : (ι → V ⊕ F) → ℕ) (ridge peak : ℝ) : Prop where
  fills : Fills r (pushRows (fun _ => Sum.inl) C) L
  ridge_bound : ListDegree (r-1) L ridge
  face_bound : ListDegree r L peak
  old_bound : ∀ S : Finset ι, S.card=r → ∀ u : S→V, project S L (fun j => .inl (u j)) ≤ C S u
  old_zero : ∀ S : Finset ι, r < S.card → ∀ u : S→V, project S L (fun j => .inl (u j)) = 0

namespace Sharing

theorem degree_shuffle {k : ℕ} {L : (ι→V ⊕ F)→ℕ} {H : ℝ} (ok : ListDegree k L H)
    (draw : Draw ι F) : ListDegree k (shuffle L draw) H := by
  intro S hs u
  let v (j : S) := (Equiv.sumCongr (Equiv.refl V) (draw j)).symm (u j)
  have eq : u = mapTuple (fun j => (shuffleEmb draw j : V⊕F → V⊕F)) S v := by
    funext j; simp [v,mapTuple,shuffleEmb]
  rw [eq,shuffle,embed_degree]
  exact ok S hs v

theorem old_shuffle (S : Finset ι) (u : S→V) (L : (ι→V⊕F)→ℕ) (draw : Draw ι F) :
    project S (shuffle L draw) (fun j => .inl (u j)) = project S L (fun j => .inl (u j)) :=
  (project_shuffle ..).trans ((fixed_load L draw (fresh_current S u)).trans (current_count L S u))

theorem sparse_shuffle (r : ℕ) (C : Rows ι V ℕ) (L : (ι→V⊕F)→ℕ) {R H : ℝ}
    (ok : SparseList r C L R H) (draw : Draw ι F) : SparseList r C (shuffle L draw) R H :=
  ⟨fills_shuffle C L ok.fills draw,degree_shuffle ok.ridge_bound draw,degree_shuffle ok.face_bound draw,
    fun S hs u => (old_shuffle S u L draw).le.trans (ok.old_bound S hs u),
    fun S hs u => (old_shuffle S u L draw).trans (ok.old_zero S hs u)⟩

omit [Fintype V] in
theorem all_old_of_fresh_empty (S : Finset ι) (u : S → V⊕F)
    (empty : fresh (testOf S u) = ∅) : ∃ v : S → V, u = fun j => .inl (v j) := by
  have each (j : S) : ∃ a, u j = .inl a := by
    cases h : u j with
    | inl a => exact ⟨a,rfl⟩
    | inr w =>
      have yes : j.val ∈ fresh (testOf S u) :=
        mem_filter.mpr ⟨mem_univ _,w, by simp [testOf,j.property,h]⟩
      rw [empty] at yes
      exact (notMem_empty _ yes).elim
  choose v hv using each
  exact ⟨v,funext hv⟩

end Sharing
open Sharing

/-- A single draw supplies both aggregate bounds and all individual inductive
certificates. Here rank h+1 is the face rank in a link and h+2 is the global
face rank. The additive logarithm counts the full finite test space. -/
theorem shared_link_lists [Nonempty F] (i : ι) (h n : ℕ) (C : Rows ι V ℕ)
    (L : V → (Other i → V⊕F) → ℕ) {D ξ A H : ℝ} (dpos : 1 ≤ D) (xpos : 0 ≤ ξ)
    (apos : 0 ≤ A) (hpos : 0 < H) (npos : 0 < n)
    (links : Fintype.card V ≤ n) (alphabet : (Fintype.card (V ⊕ F):ℝ) ≤ D*n)
    (pool : n ≤ Fintype.card F) (room : h ≤ Fintype.card (Other i))
    (valid : ∀ a, SparseList (h+1) (linkRows i a C) (L a) (ξ*n) H)
    (ridge : ∀ (T S : Finset ι) (sub : S ⊆ T), T.card=h+2 → S.card=h+1 → ∀ u,
        ((marginal sub (C T) u : ℕ):ℝ) ≤ A*n) :
    ∃ W : V → (Other i → V⊕F) → ℕ,
      (∀ a, SparseList (h+1) (linkRows i a C) (W a) (ξ*n) H) ∧
      (∀ S : Finset (Other i), S.card=h+1 → ∀ u,
        ((∑ a, project S (W a) u:ℕ):ℝ) ≤
          (2*D^h*ξ+A)*n + H*Real.log ((Fintype.card (Test (Other i) V F):ℝ)+1)) ∧
      (∀ S : Finset (Other i), S.card=h+2 → ∀ u,
        ((∑ a, project S (W a) u:ℕ):ℝ) ≤
          2*(D^h*ξ+A) + H*Real.log ((Fintype.card (Test (Other i) V F):ℝ)+1)) := by
  let logTerm := H*Real.log ((Fintype.card (Test (Other i) V F):ℝ)+1)
  have posLog : 0 ≤ logTerm := mul_nonneg hpos.le (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card (Test (Other i) V F))]))
  have coef : 0 ≤ D^h*ξ := mul_nonneg (pow_nonneg (zero_le_one.trans dpos) _) xpos
  obtain ⟨draw,successful⟩ := link_pool L h n dpos xpos apos hpos npos links alphabet pool room
    (fun a => by simpa [ListDegree] using (valid a).ridge_bound) (fun a => (valid a).face_bound)
    (aggregate_old i h C L (fun a => (valid a).old_bound) ridge)
  let W (a : V) := shuffle (L a) (draw a)
  have good a : SparseList (h+1) (linkRows i a C) (W a) (ξ*n) H :=
    sparse_shuffle _ _ _ (valid a) _
  have loadEq (S : Finset (Other i)) (u : S→V⊕F) :
      (∑ a, load (L a) (draw a) (testOf S u)) = ∑ a, project S (W a) u :=
    sum_congr rfl fun a _ => (project_shuffle ..).symm
  refine ⟨W,good,?_,?_⟩
  · intro S rank u
    change _ ≤ _ + logTerm
    by_cases fr : (fresh (testOf S u)).Nonempty
    · have split := split_scope (testOf S u)
      rw [scope_test,rank] at split
      have positive := card_pos.mpr fr
      have small : (scope (strip (testOf S u))).card ≤ h := by omega
      have size : (scope (testOf S u)).card = h+1 := (congrArg card (scope_test S u)).trans rank
      have out := successful (testOf S u) size.ge (by omega) fr
      rw [ite_eq_left small,size,show h+2-(h+1)=1 by omega,pow_one,loadEq] at out
      have normalized : ((∑ a, project S (W a) u:ℕ):ℝ) ≤ 2*(D^h*ξ*n)+logTerm := by
        convert out using 1
        congr! 8
      nlinarith only [normalized,mul_nonneg apos (Nat.cast_nonneg n : (0:ℝ)≤n)]
    · obtain ⟨v,rfl⟩ := all_old_of_fresh_empty S u (not_nonempty_iff_eq_empty.mp fr)
      have mass := Nat.cast_le (α:=ℝ).mpr (sum_le_sum (fun a (_ : a∈univ) => (good a).old_bound S rank v))
      rw [total_link] at mass
      have m := mass.trans (ridge _ _ _ (by rw [up_card,rank]) (by simpa [offType] using rank) _)
      exact m.trans (by nlinarith [mul_nonneg coef (Nat.cast_nonneg n : (0:ℝ)≤n)])
  · intro S rank u
    change _ ≤ _ + logTerm
    by_cases fr : (fresh (testOf S u)).Nonempty
    · have size : (scope (testOf S u)).card = h+2 := (congrArg card (scope_test S u)).trans rank
      have out := successful (testOf S u) (by omega) size.le fr
      rw [size,Nat.sub_self,pow_zero,mul_one,loadEq] at out
      have normalized : ((∑ a, project S (W a) u:ℕ):ℝ) ≤ 2*(if (scope (strip (testOf S u))).card≤h then D^h*ξ else A)+logTerm := by
        convert out using 1
        congr! 8
      split_ifs at normalized <;> linarith only [normalized,apos,coef]
    · obtain ⟨v,rfl⟩ := all_old_of_fresh_empty S u (not_nonempty_iff_eq_empty.mp fr)
      simp only [fun a => (good a).old_zero S (by omega) v,sum_const_zero,Nat.cast_zero]
      linarith

end DesignThresholds.PartiteList
