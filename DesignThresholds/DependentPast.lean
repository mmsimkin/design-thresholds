module

public import DesignThresholds.DependentInput
public import DesignThresholds.PrecoverInput
public import DesignThresholds.PartitePrecoverData

@[expose] public section

/-! Fixed lists control the main degrees lost to every earlier pivot prefix. -/
noncomputable section
namespace DesignThresholds.Dependent
open Finset Precover
open scoped Classical
variable {V Ω : Type*} [DecidableEq V]

def revealed (Q pivots : Finset (Finset V)) := Q.filter fun B=>∃S∈pivots,S⊆B
def lostList (Q pivots : Finset (Finset V)) (e : Finset V) :=
  (star Q e).filter fun B=>∃S∈pivots,S⊆B ∧ ¬S⊆e

theorem reveal_or_little (Q pivots past : Finset (Finset V)) (sub : past⊆pivots) (e : Finset V) :
    star Q e⊆revealed Q past ∨ star Q e∩revealed Q past⊆lostList Q pivots e := by
  by_cases has : ∃S∈past,S⊆e
  · obtain ⟨S,hs,inc⟩ := has
    exact Or.inl (fun B hb=>mem_filter.mpr ⟨(mem_filter.mp hb).1,S,hs,inc.trans (mem_filter.mp hb).2⟩)
  · apply Or.inr
    intro B hb
    obtain ⟨hit,old⟩ := mem_inter.mp hb
    obtain ⟨_,S,hs,inside⟩ := mem_filter.mp old
    exact mem_filter.mpr ⟨hit,S,sub hs,inside,fun inc=>has ⟨S,hs,inc⟩⟩

theorem reveal_admissible (Q F pivots past : Finset (Finset V)) (sub : past⊆pivots) {δ : ℝ}
    (small : ∀e∈F,((lostList Q pivots e).card:ℝ)≤δ) : Admissible (starFamily Q F) δ (revealed Q past) := by
  intro _ hit
  obtain ⟨e,he,rfl⟩ := mem_image.mp hit
  exact (reveal_or_little Q pivots past sub e).imp_right (fun s=>(Nat.cast_le.mpr (card_le_card s)).trans (small e he))

theorem ordinary_lists {n q r lam : ℕ} {γ : ℝ} (D : OrdinaryData q r lam n γ) (gp : 0≤γ) :
    ∀e∈ordinary n r,((lostList (ordinary n q) D.candidates e).card:ℝ)≤
      (r+1:ℕ)*(2:ℝ)^r*γ^(r+1)*(n:ℝ)^(q-r) := by
  intro e he
  simpa only [mem_ordinary.mp he] using! sparse_obstruction (q:=q) e D.candidates (fun _ he=>D.pivot_rank he) (pow_nonneg gp _)
    (D.past_ridge gp Subset.rfl)

theorem partite_lists {n q r lam : ℕ} {γ : ℝ} (D : Precover.Partite.Data q r lam n γ) (qp : 1≤q) (gp : 0≤γ) :
    ∀e∈partite q n r,((lostList (partite q n q) D.candidates e).card:ℝ)≤
      (r+1:ℕ)*(2:ℝ)^r*((q:ℝ)^r*(q*γ^(r+1)))*(n:ℝ)^(q-r) := by
  intro e he
  simpa only [(mem_partite.mp he).1] using! Precover.Partite.sparse_obstruction e D.candidates qp (fun _ he=>D.pivot_rank he)
    (mul_nonneg (Nat.cast_nonneg q (α:=ℝ)) (pow_nonneg gp _)) (D.past_ridge gp qp Subset.rfl)

theorem fixed_losses {u a K : ℝ} (up : 0<u) (ap : 0<a) (kp : 0<K) :
    ∃δ > (0:ℝ),∀ (n s : ℕ),1≤n → ∀ (w : Ω→ℝ) (U : Finset Ω) (P : Ω→Finset (Finset V))
      (Q F pivots : Finset (Finset V)), (∀x∈U,0≤w x) →
      Upper w U P Q (K*Real.log n/(n:ℝ)^s) → (∀e∈F,((lostList Q pivots e).card:ℝ)≤δ*(n:ℝ)^s) →
      mass w (U.filter (fun x=>∃e∈F,u*Real.log n≤((P x∩lostList Q pivots e).card:ℝ)))≤
        F.card*(mass w U*(n:ℝ)^(-a)) := by
  obtain ⟨δ,dp,estimate⟩ := sparse_list (Ω:=Ω) (E:=Finset V) up ap kp
  refine ⟨δ,dp,?_⟩
  intro n s big w U P Q F pivots nn upper small
  let bad (x : Ω) (e : Finset V) := u*Real.log n≤((P x∩lostList Q pivots e).card:ℝ)
  have point (x) (hx : x∈U) : (if ∃e∈F,bad x e then w x else 0)≤∑e∈F,if bad x e then w x else 0 := by
    split
    · next yes=>
        obtain ⟨e,he,hit⟩ := yes
        simpa only [ite_eq_left hit] using single_le_sum (f:=fun i=>if bad x i then w x else 0)
          (fun i _=>ite_nonneg (nn x hx) le_rfl) he
    · exact sum_nonneg fun i _=>ite_nonneg (nn x hx) le_rfl
  change mass w (U.filter (fun x=>∃e∈F,bad x e))≤_
  rw [mass,sum_filter]
  apply (sum_le_sum point).trans
  rw [sum_comm]
  calc (∑e∈F,∑x∈U,if bad x e then w x else 0) ≤ ∑_e∈F,mass w U*(n:ℝ)^(-a) := sum_le_sum fun e he=>by
         rw [←sum_filter]
         exact estimate n s big w U P Q _ nn upper ((filter_subset ..).trans (filter_subset ..)) (small e he)
       _ = _ := by simp

end DesignThresholds.Dependent
