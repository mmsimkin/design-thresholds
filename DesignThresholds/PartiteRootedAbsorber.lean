module

public import DesignThresholds.PartiteCompact
public import DesignThresholds.RankOneTemplate
public import DesignThresholds.PartiteRootedStates

@[expose] public section

/-! Bounded rooted absorbers in equal physical parts, with old intersections
contained in actual input faces and prescribed fresh part labels. -/
noncomputable section
namespace DesignThresholds.PartiteAbsorber
open Finset RefinedAbsorption RefinedAbsorption.Absorber17 Template
open scoped Classical

/-- For bounded old ground, a common width and block budget work before the
ambient order and the particular balanced family are chosen. The width of
the actual pattern may be smaller. -/
theorem bounded_pattern_of_two_le (q r h : ℕ) (hr : 2≤r) (rq : r<q) :
    ∃ width b : ℕ,∀ n (O : Finset (Fin q×Fin n)) (J : Finset (Finset (Fin q×Fin n))),
      O.card≤h → O.card<n → J⊆O.powersetCard r → J⊆partite q n r →
      Robust.Balanced q r n (fun e=>if e∈J then 1 else 0) →
      ∃ N≤width,Nonempty (ColoredRooted O J r N b) := by
  obtain ⟨Z⟩ := exists_gadget rq.le
  let copies := 2^(q.choose r)*2^h
  let cost := copies*(Z.Rest∪ACg Z.toACAbsorber).card
  refine ⟨r*cost,cost+2^h,?_⟩
  intro n O J small room pool legal balance
  obtain ⟨D,pos,neg,roots,roots',amount⟩ := PartiteLift.physical_multiData_of_room J O room legal balance
  have ordered (t : Fin D.k₁⊕Fin D.k₂) (i) : (emb D t i).1=i := by
    cases t with
    | inl a => exact pos a i
    | inr a => exact neg a i
  have rooted (t : Fin D.k₁⊕Fin D.k₂) : ∃e∈J,(univ.map (emb D t))∩O⊆e := by
    cases t with
    | inl a => exact roots a
    | inr a => exact roots' a
  have sz : J.card≤2^h := by
    have sub : J⊆O.powerset := fun e he=>mem_powerset.mpr (mem_powersetCard.mp (pool he)).1
    exact (card_le_card sub).trans ((card_powerset _).le.trans (Nat.pow_le_pow_right (by decide) small))
  have copies_bound : D.k₁+D.k₂≤copies := by
    have signed := amount.trans (mul_le_mul_of_nonneg_right
      (show (2:ℤ)^(q.choose r)-1≤2^(q.choose r) by omega) (Nat.cast_nonneg _))
    have abs : D.k₁+D.k₂≤2^(q.choose r)*J.card := by exact_mod_cast signed
    exact abs.trans (Nat.mul_le_mul_left _ sz)
  let E := Abs D Z.toACAbsorber
  obtain ⟨B,T,off,on,rainbow,fresh,owner,cap⟩ := rooted_states D Z Prod.fst O hr rq
    (fun e he=>(mem_partite.mp (legal he)).1)
    (fun e he=>injOn_of_card_image_eq ((mem_partite.mp (legal he)).2.trans (mem_partite.mp (legal he)).1.symm)) ordered rooted
  have count : E.card≤cost := cap.trans (Nat.mul_le_mul_right _ copies_bound)
  obtain ⟨N,limit,⟨pat⟩⟩ := compress O J Function.Embedding.inl (gluedPart D Z Prod.fst) (fun _=>rfl)
    E B T (by omega) rq.le pool off on rainbow (fun f hf=>by
      obtain ⟨v,hv,never⟩ := fresh f hf
      refine ⟨⟨v,hv,?_⟩,owner f hf⟩
      rintro hit
      obtain ⟨x,_,rfl⟩ := mem_map.mp hit
      exact never x rfl)
  exact ⟨N,limit.trans (Nat.mul_le_mul_left r count),pat.widen (Nat.add_le_add count sz)⟩

/-- At rank one a balanced family itself decomposes: match all of its
equally sized part fibers to one common enumeration. -/
theorem singleton_pattern {q n : ℕ} (hq : 0<q) (O : Finset (Fin q×Fin n)) (J : Finset (Finset (Fin q×Fin n)))
    (pool : J⊆O.powersetCard 1) (legal : J⊆partite q n 1)
    (balanced : Robust.Balanced q 1 n (fun e=>if e∈J then 1 else 0)) : Nonempty (ColoredRooted O J 1 0 J.card) := by
  let j : Fin q := ⟨0,hq⟩
  let slots := RankOne.labels J j
  have same (i : Fin q) : slots.card=(RankOne.labels J i).card := by
    have eq := balanced 0 (by decide) ∅ (by simp) {j} (by simp) {i} (by simp) (by simp) (by simp)
    simpa only [slots,RankOne.rank_one_projection] using eq
  obtain ⟨Y,_,rankY,counts⟩ := RankOne.service slots slots Subset.rfl (fun _ _=>univ) (RankOne.labels J)
    (fun i=>⟨slots.equivFin.trans ((finCongr (same i)).trans (RankOne.labels J i).equivFin.symm),fun _=>mem_univ _⟩)
  have dec : IsDecomposition q 1 J Y := by
    refine ⟨fun f hf=>(mem_partite.mp (legal hf)).1,fun Q hQ=>(mem_partite.mp (rankY Q hQ)).1,?_⟩
    intro e he
    obtain ⟨⟨i,x⟩,rfl⟩ := card_eq_one.mp he
    have iff : x∈RankOne.labels J i ↔ {(i,x)}∈J :=
      ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩
    simpa only [iff,degree,cliqueMult] using counts i x
  have zero : IsDecomposition q 1 (∅ : Finset (Finset (Fin q×Fin n))) ∅ :=
    ⟨fun e he=>(notMem_empty e he).elim,fun e he=>(notMem_empty e he).elim,fun _ _=>by simp [cliqueMult]⟩
  have id : gmap (Function.Embedding.refl (Fin q×Fin n)) J=J := by
    ext t
    simp [mem_gmap]
  obtain ⟨N,width,yes⟩ := compress O J (Function.Embedding.refl _) Prod.fst (fun _=>rfl) ∅ ∅ Y (by decide) hq pool zero
    (by simpa only [id,empty_union] using dec) (fun Q hQ=>by
      rw [empty_union] at hQ
      exact injOn_of_card_image_eq ((mem_partite.mp (rankY Q hQ)).2.trans (mem_partite.mp (rankY Q hQ)).1.symm)) (by simp)
  have z : N=0 := by simpa using width
  simpa [z] using yes

/-- Uniform named patterns for every positive design rank. -/
theorem bounded_pattern (q r h : ℕ) (hr : 1≤r) (rq : r<q) :
    ∃ width b : ℕ,∀ n (O : Finset (Fin q×Fin n)) (J : Finset (Finset (Fin q×Fin n))),
      O.card≤h → O.card<n → J⊆O.powersetCard r → J⊆partite q n r →
      Robust.Balanced q r n (fun e=>if e∈J then 1 else 0) →
      ∃ N≤width,Nonempty (ColoredRooted O J r N b) := by
  by_cases one : r=1
  · subst r
    refine ⟨0,2^h,?_⟩
    intro n O J small _ pool legal balanced
    obtain ⟨c⟩ := singleton_pattern (by omega) O J pool legal balanced
    have sub : J⊆O.powerset := fun e he=>mem_powerset.mpr (mem_powersetCard.mp (pool he)).1
    exact ⟨0,le_rfl,c.widen ((card_le_card sub).trans ((card_powerset _).le.trans (Nat.pow_le_pow_right (by decide) small)))⟩
  · exact bounded_pattern_of_two_le q r h (by omega) rq

/-- A genuine two-state rooted absorber in the given physical host. Its
budget and required order only depend on q,r and the maximum old-ground size. -/
theorem bounded_rooted_absorber (q r h : ℕ) (hr : 1≤r) (rq : r<q) :
    ∃ n₀ b : ℕ,∀ n≥n₀,∀ (O : Finset (Fin q×Fin n)) (J : Finset (Finset (Fin q×Fin n))),
      O.card≤h → J⊆O.powersetCard r → J⊆partite q n r →
      Robust.Balanced q r n (fun e=>if e∈J then 1 else 0) →
      ∃ E Q₀ Q₁ : Finset (Finset (Fin q×Fin n)), E⊆partite q n r ∧ Q₀∪Q₁⊆partite q n q ∧
        IsDecomposition q r E Q₀ ∧ IsDecomposition q r (J∪E) Q₁ ∧
        E.card≤b ∧ Q₀.card≤b ∧ Q₁.card≤b ∧
        (∀ f∈E,(∃v∈f,v∉O) ∧ ∃ e∈J,f∩O⊆e) ∧ Disjoint E J := by
  obtain ⟨width,b,build⟩ := bounded_pattern q r h hr rq
  refine ⟨h+width+1,b,?_⟩
  intro n hn O J size pool rank balanced
  obtain ⟨N,small,⟨c⟩⟩ := build n O J size (by omega) pool rank balanced
  obtain ⟨σ,inj,fresh,typed⟩ := c.assignment (by omega)
  obtain ⟨E,Q₀,Q₁,er,br,off,on,_,bounded⟩ := c.realize pool σ inj fresh typed
  exact ⟨E,Q₀,Q₁,er,br,off,on,bounded⟩

end DesignThresholds.PartiteAbsorber
