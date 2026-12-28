module

public import DesignThresholds.ConditionalTests

@[expose] public section

/-! Inclusion moments after revealing a complete set of core indicators. -/
noncomputable section
namespace DesignThresholds.Process.Arrival
open Finset Bernoulli
open scoped Classical
variable {E I : Type} [DecidableEq E] [Fintype E]

def enough (F : Finset I) (S : I→Finset E) (k : I→ℕ) (P : Finset E) : Prop :=
  ∀i∈F,k i≤(S i∩P).card

def touched (F : Finset I) (S : I→Finset E) (W : Finset E) := F.filter (fun i=>¬Disjoint (S i) W)

omit [Fintype E] in
theorem touched_count (F : Finset I) (S : I→Finset E) (W : Finset E) (d : ℕ)
    (width : ∀x∈W,(F.filter (fun i=>x∈S i)).card≤d) : (touched F S W).card≤d*W.card := by
  have sub : touched F S W⊆W.biUnion (fun x=>F.filter (fun i=>x∈S i)) := by
    intro i hi;obtain ⟨x,sx,wx⟩ := not_disjoint_iff.mp (mem_filter.mp hi).2
    exact mem_biUnion.mpr ⟨x,wx,mem_filter.mpr ⟨(mem_filter.mp hi).1,sx⟩⟩
  exact (card_le_card sub).trans ((card_biUnion_le_card_mul _ _ d width).trans_eq (mul_comm ..))

theorem star_history {Q R V W : Finset E} (rq : R⊆Q) (vr : V⊆R) (fresh : W⊆Q\R)
    {p : ℝ} (hp : 0≤p) (pu : p≤1) (F : Finset I) (S : I→Finset E) (k : I→ℕ)
    (pass : ∀i∈touched F S W,1/2≤prob (Q\R) p (fun K=>k i≤(S i∩(V∪K)).card))
    (d : ℕ) (width : ∀x∈W,(F.filter (fun i=>x∈S i)).card≤d) :
    prob Q p (fun H=>H∩R=V ∧ enough F S k H ∧ W⊆H) ≤
      prob Q p (fun H=>H∩R=V ∧ enough F S k H)*((2:ℝ)^d*p)^W.card := by
  let T := touched F S W
  let test (i : I) (K : Finset E) := k i≤(S i∩(V∪K)).card
  let other (K : Finset E) := ∀i∈F\T,test i K
  have inc (i : I) : Increasing (test i) := fun _ _ sub hi=>hi.trans
    (card_le_card (fun _ z=>mem_inter.mpr ⟨(mem_inter.mp z).1,(mem_union.mp (mem_inter.mp z).2).elim
      (mem_union_left _) (fun hx=>mem_union_right _ (sub hx))⟩))
  have mono : Increasing other := fun _ _ sub h i hi=>inc i sub (h i hi)
  have ignore (A) (aw : A⊆W) (K : Finset E) (_ : K⊆(Q\R)\W) : other (A∪K)↔other K := by
    constructor
    · intro ok i hi
      have no : Disjoint (S i) W := by
        by_contra bad;exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,bad⟩)
      have eq : S i∩(V∪(A∪K))=S i∩(V∪K) := by
        ext x
        constructor
        · intro hx;obtain ⟨sx,m⟩ := mem_inter.mp hx
          exact mem_inter.mpr ⟨sx,(mem_union.mp m).elim (mem_union_left _) (fun ax=>
            mem_union_right _ ((mem_union.mp ax).resolve_left (fun ha=>disjoint_left.mp no sx (aw ha))))⟩
        · intro hx;obtain ⟨inS,m⟩ := mem_inter.mp hx
          exact mem_inter.mpr ⟨inS,(mem_union.mp m).elim (mem_union_left _) (fun hk=>mem_union_right _ (mem_union_right _ hk))⟩
      simpa only [test,eq] using ok i hi
    · exact mono subset_union_right
  have split (K : Finset E) : enough F S k (V∪K)↔other K ∧ ∀i∈T,test i K := by
    constructor
    · intro ok;exact ⟨fun i hi=>ok i (mem_sdiff.mp hi).1,fun i hi=>ok i (mem_filter.mp hi).1⟩
    · rintro ⟨far,near⟩ i hi
      by_cases t : i∈T
      · exact near i t
      · exact far i (mem_sdiff.mpr ⟨hi,t⟩)
  have sep (K : Finset E) : W⊆V∪K ↔ W⊆K := by
    constructor
    · intro h x hx;exact (mem_union.mp (h hx)).resolve_left (fun hv=>(mem_sdiff.mp (fresh hx)).2 (vr hv))
    · intro h;exact h.trans subset_union_right
  have paid := upper_after_tests fresh hp pu other mono ignore test T (fun i _=>inc i) pass d (touched_count F S W d width)
  rw [fixed_history rq vr,fixed_history rq vr,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (weight_nonneg hp pu)
  simpa only [split,sep] using paid

end DesignThresholds.Process.Arrival
