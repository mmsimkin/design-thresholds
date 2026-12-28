module

public import DesignThresholds.FreshBulk
public import DesignThresholds.PartiteBulkPhysical

@[expose] public section

/-! Erasure to independent samples of physical transversal blocks. Only the
positive-residual main domain has to remain fresh after the pivot exposures. -/
noncomputable section
open scoped Classical
namespace DesignThresholds
open Finset
namespace Bulk.Partite
variable {n q r : ℕ}

def Leaves (r : ℕ) (m : Face q n→ℕ) (Y H : Finset (Face q n)) : Prop :=
  ∃ P⊆H,∃ L⊆Y,∀ f∈partite q n r,degree P f=m f-if f∈L then 1 else 0

theorem Leaves.mono {m : Face q n→ℕ} {Y H K : Finset (Face q n)} (yes : Leaves r m Y H) (sub : H⊆K) :
    Leaves r m Y K := by
  obtain ⟨P,inH,rest⟩ := yes
  exact ⟨P,inH.trans sub,rest⟩

private theorem failure_eq (m : Face q n→ℕ) (Y Z : Finset (Face q n)) (p pAux : ℝ) :
    failure (q:=q) r m Y Z p pAux =
    Bernoulli.expect (blocks r m Y Z) p (fun M =>
      Bernoulli.prob (host q Z) pAux (fun A => ¬Leaves r m Y (M∪A))) := by
  classical
  let good := univ.filter (eligible (q:=q) r m Y Z)
  let val : host q Z ↪ Face q n := Function.Embedding.subtype _
  have main : good.map val=blocks r m Y Z := by
    ext Q
    constructor
    · rintro h
      obtain ⟨i,hi,rfl⟩ := mem_map.mp h
      exact (mem_filter.mp hi).2
    · intro h
      exact mem_map.mpr ⟨⟨Q,(mem_filter.mp h).1⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  have aux : univ.map val=host q Z := by
    ext Q
    simp [val]
  have eq : failure (q:=q) r m Y Z p pAux =
      VariableBernoulli.expect (univ : Finset (host q Z)) (fun i => if eligible r m Y Z i then p else 0) (fun M =>
      VariableBernoulli.expect univ (fun _ => pAux) (fun A =>
        if ¬Success r m Y Z M A then 1 else 0)) := by
    unfold failure VariableBernoulli.expect
    simp only [powerset_univ,mul_sum]
    apply sum_congr rfl
    intro M _
    apply sum_congr rfl
    intro A _
    by_cases ok : Success r m Y Z M A <;> simp [ok]
  rw [eq,VariableBernoulli.expect_mask,←main, Bernoulli.expect_map]
  apply Bernoulli.expect_congr
  intro M _
  rw [VariableBernoulli.expect_constant_rate,←Bernoulli.expect_indicator]
  conv_rhs => arg 1; rw [←aux]
  rw [Bernoulli.expect_map]
  apply Bernoulli.expect_congr
  intro A _
  have same : Success r m Y Z M A ↔ Leaves r m Y (M.map val∪A.map val) := by
    simp only [Success,Leaves,map_eq_image,image_union]
    rfl
  simp only [same]

/-- Permitted blocks used by the bulk packing avoid Z even if additional
physical main and auxiliary bits were sampled on other domains. -/
theorem failure_on_fresh (m : Face q n→ℕ) (Y Z mainPool auxPool : Finset (Face q n))
    (main : blocks r m Y Z⊆mainPool) (aux : host q Z⊆auxPool)
    {p pAux : ℝ} (hp : 0≤p) (hp' : p≤1) (ha : 0≤pAux) (ha' : pAux≤1) :
    Bernoulli.expect mainPool p (fun M => Bernoulli.prob auxPool pAux (fun A =>
      ¬Leaves r m Y ((M∪A)∩host q Z))) ≤ failure (q:=q) r m Y Z p pAux := by
  rw [failure_eq,←Bernoulli.expect_inter _ _ main]
  apply Bernoulli.expect_mono _ hp hp'
  intro M _
  rw [←Bernoulli.prob_inter _ _ aux]
  apply Bernoulli.prob_mono_event ha ha'
  intro A _ no yes
  apply no (yes.mono ?_)
  have blocks : blocks r m Y Z⊆host q Z := filter_subset ..
  intro Q hQ
  rcases mem_union.mp hQ with h|h
  · exact mem_inter.mpr ⟨mem_union_left _ (mem_inter.mp h).1,blocks (mem_inter.mp h).2⟩
  · exact mem_inter.mpr ⟨mem_union_right _ (mem_inter.mp h).1,(mem_inter.mp h).2⟩

end Bulk.Partite
end DesignThresholds
