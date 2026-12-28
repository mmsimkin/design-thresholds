module

public import DesignThresholds.PartiteMultiData

@[expose] public section

/-! Physical balance of a simple family implies the equal signed marginals
needed by the rooted partite filling, including rows outside their type. -/
noncomputable section
namespace DesignThresholds.PartiteLift
open Finset RefinedAbsorption.Absorber17
open scoped Classical
variable {q n r : ℕ}
local notation "Face" => Row (Fin q) (Fin n)

private theorem typed_of_legal {e : Face} {k} (he : e∈partite q n k) : Typed (e.image Prod.fst) e :=
  ⟨rfl,injOn_of_card_image_eq ((mem_partite.mp he).2.trans (mem_partite.mp he).1.symm)⟩

theorem restricted_eq {e u : Face} {I T : Finset (Fin q)} (sub : T⊆I)
    (he : Typed I e) (hu : Typed T u) : restrict T e=u ↔ u⊆e := by
  constructor
  · rintro rfl;exact filter_subset ..
  · intro small
    have same : (restrict T e).card=u.card := by
      rw [←card_image_of_injOn (typed_restrict sub he).2,(typed_restrict sub he).1,←hu.1,card_image_of_injOn hu.2]
    refine (eq_of_subset_of_card_le ?_ same.le).symm
    intro v hv
    exact mem_filter.mpr ⟨small hv,hu.1 ▸ mem_image_of_mem Prod.fst hv⟩

private theorem marginal_indicator (J : Finset Face) (I T : Finset (Fin q)) (u : Face) :
    marginal T (slice I (indicatorRows J)) u=((J.filter (fun e=>e.image Prod.fst=I ∧ restrict T e=u)).card:ℤ) := by
  simp only [marginal,Finsupp.mapDomain,Finsupp.sum,_root_.sum_apply,slice,Finsupp.support_filter,
    indicatorRows_support,Finsupp.filter_apply,indicatorRows_apply,sum_filter]
  rw [←sum_boole (R:=ℤ)]
  apply sum_congr rfl
  intro e he
  by_cases i : e.image Prod.fst=I <;> by_cases same : restrict T e=u <;> simp [i,same,he]

private theorem projection_indicator (J : Finset Face) (rank : J⊆partite q n r)
    {I : Finset (Fin q)} (hi : I.card=r) (u : Face) :
    Robust.projection (fun e=>if e∈J then 1 else 0) I u=(J.filter (fun e=>e.image Prod.fst=I ∧ u⊆e)).card := by
  rw [Robust.projection,sum_boole]
  apply congrArg card
  ext e
  simp only [star,mem_filter]
  exact ⟨fun h=>⟨h.2,h.1.1.2,h.1.2⟩,fun h=>⟨⟨⟨hi ▸ rank h.1,h.2.1⟩,h.2.2⟩,h.1⟩⟩

theorem balanced_indicator (J : Finset Face) (rank : J⊆partite q n r)
    (balance : Robust.Balanced q r n (fun e=>if e∈J then 1 else 0)) : Balanced univ r (indicatorRows J) := by
  intro I hI K hK T sub sub' small
  ext u
  rw [marginal_indicator,marginal_indicator]
  have describe (P : Finset (Fin q)) (inc : T⊆P) (he : Face) (inJ : he∈J) (typ : he.image Prod.fst=P) : Typed T (restrict T he) :=
    typed_restrict inc (typ ▸ typed_of_legal (rank inJ))
  by_cases good : Typed T u
  · have compare (P : Finset (Fin q)) (inc : T⊆P) : J.filter (fun e=>e.image Prod.fst=P ∧ restrict T e=u)=
        J.filter (fun e=>e.image Prod.fst=P ∧ u⊆e) := by
      ext e
      simp only [mem_filter]
      constructor
      · rintro ⟨inJ,typ,eq⟩
        exact ⟨inJ,typ,(restricted_eq inc (typ ▸ typed_of_legal (rank inJ)) good).mp eq⟩
      · rintro ⟨inJ,typ,le⟩
        exact ⟨inJ,typ,(restricted_eq inc (typ ▸ typed_of_legal (rank inJ)) good).mpr le⟩
    rw [compare I sub,compare K sub',←projection_indicator J rank (mem_powersetCard.mp hI).2,
      ←projection_indicator J rank (mem_powersetCard.mp hK).2]
    apply congrArg (Nat.cast (R:=ℤ))
    have card : u.card=T.card := by rw [←good.1,card_image_of_injOn good.2]
    exact balance T.card small u (mem_partite.mpr ⟨card,congrArg Finset.card good.1⟩)
      I (mem_ordinary.mpr (mem_powersetCard.mp hI).2) K (mem_ordinary.mpr (mem_powersetCard.mp hK).2)
      (good.1 ▸ sub) (good.1 ▸ sub')
  · have empty (P : Finset (Fin q)) (inc : T⊆P) : J.filter (fun e=>e.image Prod.fst=P ∧ restrict T e=u)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨inJ,typ,eq⟩ := mem_filter.mp he
      exact good (eq ▸ describe P inc e inJ typ)
    rw [empty I sub,empty K sub']

/-- The input is a balanced simple family of physical transversal r-faces.
No condition on how its smaller projections are presented is needed. -/
theorem physical_multiData (J : Finset Face) (old : Face) (z : Fin q→Fin n)
    (fresh : ∀i,(i,z i)∉old) (rank : J⊆partite q n r)
    (balanced : Robust.Balanced q r n (fun e=>if e∈J then 1 else 0)) :
    ∃ D : MultiData q r (Fin q×Fin n) J,
      (∀i k,(D.P i k).1=k) ∧ (∀i k,(D.M i k).1=k) ∧
      (∀i,∃e∈J,(univ.map (D.P i))∩old⊆e) ∧ (∀i,∃e∈J,(univ.map (D.M i))∩old⊆e) ∧
      (D.k₁:ℤ)+D.k₂≤((2:ℤ)^(q.choose r)-1)*J.card := by
  exact rooted_multiData J old z fresh (fun e he=>⟨(mem_partite.mp (rank he)).1,(typed_of_legal (rank he)).2⟩)
    (balanced_indicator J rank balanced)

/-- A bounded old ground leaves a private filling label in every part. -/
theorem physical_multiData_of_room (J : Finset Face) (old : Face) (room : old.card<n)
    (rank : J⊆partite q n r) (balanced : Robust.Balanced q r n (fun e=>if e∈J then 1 else 0)) :
    ∃ D : MultiData q r (Fin q×Fin n) J,
      (∀i k,(D.P i k).1=k) ∧ (∀i k,(D.M i k).1=k) ∧
      (∀i,∃e∈J,(univ.map (D.P i))∩old⊆e) ∧ (∀i,∃e∈J,(univ.map (D.M i))∩old⊆e) ∧
      (D.k₁:ℤ)+D.k₂≤((2:ℤ)^(q.choose r)-1)*J.card := by
  have existsFresh (i : Fin q) : ∃ t : Fin n,(i,t)∉old := by
    by_contra! covers
    let label : Fin n ↪ Fin q×Fin n := ⟨Prod.mk i,fun _ _ eq=>congrArg Prod.snd eq⟩
    have sub : univ.map label⊆old := by
      intro x hx
      obtain ⟨j,_,rfl⟩ := mem_map.mp hx
      exact covers j
    have le : n≤old.card := by simpa using card_le_card sub
    exact room.not_ge le
  choose z fresh using existsFresh
  exact physical_multiData J old z fresh rank balanced

end DesignThresholds.PartiteLift
