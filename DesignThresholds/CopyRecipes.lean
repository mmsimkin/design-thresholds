module

public import DesignThresholds.OrdinaryCopies

@[expose] public section

/-! Uniform finite names for signed-copy recipes. A rebuilt site may have a
different raw integer filling while all retained sites keep the same name type. -/
noncomputable section
namespace DesignThresholds.Template.TopPlacement
open Replacement Signed

structure CopyRecipe (n N : ℕ) where
  old : Site n
  pattern : Finset (NamedSet (Fin N) (Fin n))

structure CopyRecipe.Valid {n N : ℕ} (a : CopyRecipe n N) (q h w oldCap : ℕ)
    (S : Site n) (P : Site n→Weights (Fin n)) : Prop where
  data : PatternData (h:=h) S a.old a.pattern P
  width : a.pattern.card≤w
  labels : a.old.card≤oldCap
  evaluate : ∀ σ : Fin N→Fin n, Function.Injective σ → (∀ i, σ i∉a.old) → ∃ row : Weights (Fin n),
    (∀ I : Site n, I.card<h+1 → project Finset.univ (h+1) row I=subfaceSum P S I.card I) ∧
    Divisible Finset.univ q (h+1) (fun I => Copies.indicator (packing a.pattern σ) I-row I)

theorem subfaceSum_unchanged {n : ℕ} {S : Site n} {P Q : Site n→Weights (Fin n)}
    (stable : ∀ T⊂S, P T=Q T) {j : ℕ} (small : j<S.card) : subfaceSum P S j=subfaceSum Q S j := by
  funext I
  apply Finset.sum_congr rfl
  intro T ht
  obtain ⟨inc,sz⟩ := Finset.mem_powersetCard.mp ht
  rw [stable T (Finset.ssubset_iff_subset_ne.mpr ⟨inc,fun eq => by rw [eq] at sz; omega⟩)]

theorem CopyRecipe.Valid.stable {n N q h w oldCap : ℕ} {S : Site n} {a : CopyRecipe n N}
    {P Q : Site n→Weights (Fin n)} (old : a.Valid q h w oldCap S P) (size : S.card=h+1)
    (same : ∀ T⊂S, P T=Q T) : a.Valid q h w oldCap S Q := by
  refine ⟨⟨old.data.inside,old.data.arities,?_⟩,old.width,old.labels,?_⟩
  · intro u hu
    obtain ⟨T,ht,I,hi,nz,inside⟩ := old.data.parent u hu
    obtain ⟨sub,sz⟩ := Finset.mem_powersetCard.mp ht
    exact ⟨T,ht,I,hi,(same _ (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun eq => by rw [eq,size] at sz; omega⟩)) ▸ nz,inside⟩
  · intro σ inj off
    obtain ⟨z,proj,congr⟩ := old.evaluate σ inj off
    exact ⟨z,fun I sm => (proj I sm).trans (congrFun (subfaceSum_unchanged same (size ▸ sm)) I),congr⟩

private def padded {n : ℕ} {A T : Type} (ι : A ↪ T) (t : NamedSet A (Fin n)) : NamedSet T (Fin n) :=
  (t.1,t.2.map ι)

private theorem padded_eval {n : ℕ} {A T : Type} [DecidableEq T] (ι : A ↪ T)
    (raw : Finset (NamedSet A (Fin n))) (σ : T→Fin n) :
    packing (raw.image (padded ι)) σ = packing raw (σ∘ι) := by
  unfold packing
  rw [Finset.image_image]
  apply Finset.image_congr
  intro u _
  simp [realize,padded,Finset.map_eq_image,Finset.image_image]

/-- Produce a bounded recipe at every top-rank site directly from its lower
hierarchy. All sizes, including the common name type, precede the host. -/
theorem uniform_copy_recipes (q h M : ℕ) (rq : h+1≤q) :
    ∃ w oldCap N n₀ : ℕ, 1≤w ∧ ∀ n≥n₀, ∀ (good : Site n→Prop) (K : ℝ) (P : Site n→Weights (Fin n)) (W : Site n→Site n),
      PhysicalHierarchy n h M K good P W → ∀ S : Site n, S.card=h+1 →
      ∃ a : CopyRecipe n N, a.Valid q h w oldCap S P := by
  classical
  obtain ⟨L,prepare⟩ := record_pattern_uniform.{0,0} h M
  let oldCap := ((h+1)*M)*h
  let N := ((h+1)+h)+L*(q*(2^q+1))
  let w := max 1 (L*(q.choose (h+1))^2)
  refine ⟨w,oldCap,N,oldCap+((h+1)+h),le_max_left ..,?_⟩
  intro n hn good K P W prior S size
  let U := (Finset.univ : Site n)
  let O := boundaryGround U h S P
  have compat (I : Site n) (_ : I⊆U) (sm:I.card<h) (T) (ht:T∈S.powersetCard h) :
      project U h (P T) I=subfaceSum P T I.card I := by
    have sz := (Finset.mem_powersetCard.mp ht).2
    simpa only [sz] using prior.projection T sz.le I (sm.trans_le sz.ge)
  obtain ⟨inc,os,olds,fill⟩ := prepare U S P size (fun T ht => by
    have sz := (Finset.mem_powersetCard.mp ht).2
    simpa only [sz] using prior.mass_le T sz.le) compat
  have cardO : O.card≤oldCap := os
  have enough : (h+1)+h≤(U \ O).card := by
    rw [Finset.card_sdiff_of_subset inc,show U.card=n by simp [U]]
    omega
  obtain ⟨Z,sub,zsz⟩ := Finset.exists_subset_card_eq enough
  have sep : Disjoint O Z := Finset.disjoint_left.mpr fun _ ho hz => (Finset.mem_sdiff.mp (sub hz)).2 ho
  obtain ⟨z,hz,short⟩ := fill Z sep zsz
  obtain ⟨root,_,rsz⟩ := Finset.exists_subset_card_eq (s:=(Finset.univ : Finset (Fin q))) (n:=h+1) (by simpa using rq)
  have rank : root∈ordinary q (h+1) := mem_ordinary.mpr rsz
  let A := Copies.CopyIds q (h+1) O Z z
  have count : Fintype.card A≤N := by
    change Fintype.card (Copies.CopyIds q (h+1) O Z z)≤_
    rw [Copies.ids_card,zsz]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ short) _
  let ι : A ↪ Fin N := (Fintype.equivFin A).toEmbedding.trans (Fin.castLEEmb count)
  let raw := Copies.signedPattern O Z z root sep rank
  let a : CopyRecipe n N := ⟨O,raw.image (padded ι)⟩
  have props (u) (hu:u∈raw) := Copies.signedPattern_parent O Z z root S P sep rank hz hu
  have preimage (u) (hu:u∈a.pattern) : ∃ t∈raw, padded ι t=u := Finset.mem_image.mp hu
  refine ⟨a,⟨⟨?_,?_,?_⟩,?_,cardO,?_⟩⟩
  · intro u hu
    obtain ⟨t,ht,rfl⟩ := preimage u hu
    exact (props t ht).2.2.1
  · intro u hu
    obtain ⟨t,ht,rfl⟩ := preimage u hu
    simpa only [padded,arity,Finset.card_map] using (props t ht).1
  · intro u hu
    obtain ⟨t,ht,rfl⟩ := preimage u hu
    obtain ⟨T,ht,I,hi,nz,inc⟩ := (props t ht).2.2.2.2
    exact ⟨T,ht,I,mem_ordinary.mpr (Finset.mem_powersetCard.mp hi).2,nz,inc⟩
  · exact Finset.card_image_le.trans ((Copies.signedPattern_bound O Z z root sep rank).trans ((Nat.mul_le_mul_right _ short).trans (le_max_right ..)))
  · intro σ inj off
    obtain ⟨v,proj,_,congr⟩ := Copies.realized_signed_record U O Z z root S P size sep rank inc (σ∘ι) (inj.comp ι.injective)
      (fun i => off (ι i)) (fun _ => Finset.mem_univ _) compat olds hz
    refine ⟨v,fun I sm => proj I (Finset.subset_univ _) sm,?_⟩
    change Divisible U q (h+1) (fun I => Copies.indicator (packing (raw.image (padded ι)) σ) I-v I)
    rw [padded_eval]
    exact congr

end DesignThresholds.Template.TopPlacement
