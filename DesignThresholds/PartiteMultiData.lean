module

public import DesignThresholds.PartiteFilling
public import DesignThresholds.Demand
public import RefinedAbsorption.Absorber17.Theorem

@[expose] public section

/-! Signed rooted partite fillings as actual positive and negative lists of
full blocks, enumerated in physical part order. -/
noncomputable section
namespace DesignThresholds.PartiteLift
open Finset RefinedAbsorption.Absorber17
open scoped Classical
variable {q r : ℕ} {V : Type} [DecidableEq V]
local notation "Face" => Row (Fin q) V

def indicatorRows (J : Finset Face) : SignedRows (Fin q) V := ∑ e∈J,Finsupp.single e (1:ℤ)

@[simp] theorem indicatorRows_apply (J : Finset Face) (e : Face) : indicatorRows J e=if e∈J then 1 else 0 := by
  simp [indicatorRows,_root_.sum_apply,Finsupp.single_apply]

@[simp] theorem indicatorRows_support (J : Finset Face) : (indicatorRows J).support=J := by
  ext e
  by_cases h : e∈J <;> simp [Finsupp.mem_support_iff,h]

omit [DecidableEq V] in
theorem unique_at_part {t : Face} (h : Typed univ t) (k : Fin q) : ∃v∈t,v.1=k := by
  exact mem_image.mp (h.1.symm ▸ mem_univ k)

def partOrder (t : Face) (h : Typed univ t) : Fin q ↪ Fin q×V :=
  ⟨fun k=>(unique_at_part h k).choose,fun i j he=> (unique_at_part h i).choose_spec.2.symm.trans
    ((congrArg Prod.fst he).trans (unique_at_part h j).choose_spec.2)⟩

omit [DecidableEq V] in
@[simp] theorem partOrder_part {t : Face} (h : Typed univ t) (k : Fin q) : (partOrder t h k).1=k := (unique_at_part h k).choose_spec.2

omit [DecidableEq V] in
@[simp] theorem partOrder_map {t : Face} (h : Typed univ t) : univ.map (partOrder t h)=t := by
  ext v
  constructor
  · rintro hit
    obtain ⟨i,_,rfl⟩ := mem_map.mp hit
    exact (unique_at_part h i).choose_spec.1
  · intro hv
    exact mem_map.mpr ⟨v.1,mem_univ _,h.2 (unique_at_part h v.1).choose_spec.1 hv (partOrder_part h _)⟩

private def copies (R : Finset Face) (mult : Face→ℕ) := ∑ t∈R,Multiset.replicate (mult t) t

omit [DecidableEq V] in
private theorem copies_mem {R : Finset Face} {mult : Face→ℕ} {t : Face} (ht : t∈copies R mult) : t∈R := by
  obtain ⟨u,hu,hit⟩ := Multiset.mem_sum.mp ht
  exact (Multiset.mem_replicate.mp hit).2.symm ▸ hu

private theorem copies_count (R : Finset Face) (mult : Face→ℕ) (e : Face) :
    ((copies R mult).filter (e⊆·)).card=∑t∈R,if e⊆t then mult t else 0 := by
  let hom : Multiset Face →+ Multiset Face :=
    ⟨⟨Multiset.filter (e⊆·),by simp⟩,Multiset.filter_add _⟩
  change (hom (∑t∈R,Multiset.replicate (mult t) t)).card=_
  rw [map_sum,Multiset.card_sum]
  apply sum_congr rfl
  intro t _
  change ((Multiset.replicate (mult t) t).filter (e⊆·)).card=_
  by_cases contains : e⊆t
  · rw [Multiset.filter_eq_self.mpr (fun v hv=>(Multiset.mem_replicate.mp hv).2.symm ▸ contains),ite_eq_left contains,Multiset.card_replicate]
  · rw [Multiset.filter_eq_nil.mpr (fun v hv=>(Multiset.mem_replicate.mp hv).2.symm ▸ contains),ite_eq_right contains,Multiset.card_zero]

private theorem inclusion_coeff (F : SignedRows (Fin q) V) (e : Face) (rank : e.card=r) :
    inclusion r F e=∑t∈F.support,if e⊆t then F t else 0 := by
  simp [inclusion,_root_.sum_apply,Finsupp.single_apply,rank]

/-- Positive and negative copies form the two multidecompositions of the same
auxiliary demand. Their difference is the given simple face family. -/
theorem multiData_of_filling (F : SignedRows (Fin q) V) (J : Finset Face) (old : Face)
    (boundary : inclusion r F=indicatorRows J)
    (geometry : ∀t∈F.support,Typed univ t ∧ ∃ e∈J,t∩old⊆e) :
    ∃ D : MultiData q r (Fin q×V) J,
      (∀i k,(D.P i k).1=k) ∧ (∀i k,(D.M i k).1=k) ∧
      (∀i,∃e∈J,(univ.map (D.P i))∩old⊆e) ∧ (∀i,∃e∈J,(univ.map (D.M i))∩old⊆e) ∧
      (D.k₁:ℤ)+D.k₂=mass F := by
  let plus := copies F.support (fun t=>(F t).toNat)
  let minus := copies F.support (fun t=>(-F t).toNat)
  let get (L : Multiset Face) (i : Fin L.toList.length) := L.toList.get i
  have present (L : Multiset Face) (i : Fin L.toList.length) : get L i∈L :=
    Multiset.mem_toList.mp (List.get_mem ..)
  have hp (i : Fin plus.toList.length) := geometry (get plus i) (copies_mem (present plus i))
  have hm (i : Fin minus.toList.length) := geometry (get minus i) (copies_mem (present minus i))
  let P (i) := partOrder (get plus i) (hp i).1
  let M (i) := partOrder (get minus i) (hm i).1
  have pcount (e : Face) : (univ.filter (fun i=>e⊆univ.map (P i))).card=(plus.filter (e⊆·)).card := by
    simp only [P,partOrder_map]
    exact (multiset_card_filter ..).symm
  have mcount (e : Face) : (univ.filter (fun i=>e⊆univ.map (M i))).card=(minus.filter (e⊆·)).card := by
    simp only [M,partOrder_map]
    exact (multiset_card_filter ..).symm
  have delta (e : Face) (he : e.card=r) :
      ((plus.filter (e⊆·)).card:ℤ)-((minus.filter (e⊆·)).card:ℤ)=if e∈J then 1 else 0 := by
    rw [show plus=copies _ _ from rfl,show minus=copies _ _ from rfl,copies_count,copies_count,
      Nat.cast_sum,Nat.cast_sum,←sum_sub_distrib,←indicatorRows_apply,←boundary,inclusion_coeff F e he]
    apply sum_congr rfl
    intro t _
    by_cases hit : e⊆t <;> simp [hit]
  let D : MultiData q r (Fin q×V) J := {
    k₁ := plus.toList.length
    k₂ := minus.toList.length
    A := fun e=>(minus.filter (e⊆·)).card
    P := P
    M := M
    cntP := fun e he=>by
      rw [pcount]
      have eq := delta e he
      let a := (plus.filter (e⊆·)).card
      let b := (minus.filter (e⊆·)).card
      change (a:ℤ)-b=if e∈J then 1 else 0 at eq
      change a=b+if e∈J then 1 else 0
      by_cases h : e∈J <;> simp only [h,ite_true,ite_false] at eq ⊢ <;> omega
    cntM := fun e _=>mcount e }
  refine ⟨D,(fun i k=>partOrder_part (hp i).1 k),(fun i k=>partOrder_part (hm i).1 k),?_,?_,?_⟩
  · intro i;simpa only [D,P,partOrder_map] using (hp i).2
  · intro i;simpa only [D,M,partOrder_map] using (hm i).2
  · simp only [D,Multiset.length_toList,plus,minus,copies,Multiset.card_sum,Multiset.card_replicate,Nat.cast_sum,←sum_add_distrib]
    unfold mass Finsupp.sum
    apply sum_congr rfl
    intro t _
    change ((F t).toNat:ℤ)+(-F t).toNat=|F t|
    by_cases h : 0≤F t
    · rw [abs_of_nonneg h];omega
    · rw [abs_of_neg (lt_of_not_ge h)];omega

/-- A rooted, part-ordered multi-absorber with a multiplicity bound depending
only on the rank, number of parts and input size. -/
theorem rooted_multiData (J : Finset Face) (old : Face) (z : Fin q→V)
    (fresh : ∀i,(i,z i)∉old)
    (typed : ∀ e∈J,e.card=r ∧ Set.InjOn Prod.fst (e:Set (Fin q×V)))
    (balanced : Balanced univ r (indicatorRows J)) :
    ∃ D : MultiData q r (Fin q×V) J,
      (∀i k,(D.P i k).1=k) ∧ (∀i k,(D.M i k).1=k) ∧
      (∀i,∃e∈J,(univ.map (D.P i))∩old⊆e) ∧ (∀i,∃e∈J,(univ.map (D.M i))∩old⊆e) ∧
      (D.k₁:ℤ)+D.k₂≤((2:ℤ)^(q.choose r)-1)*J.card := by
  have bound (I : Finset (Fin q)) : mass (slice I (indicatorRows J))≤(J.card:ℤ) := by
    unfold mass Finsupp.sum
    have cap : (slice I (indicatorRows J)).support⊆J := by
      rw [slice,Finsupp.support_filter,indicatorRows_support]
      exact filter_subset ..
    have one (t) (ht : t∈(slice I (indicatorRows J)).support) : |slice I (indicatorRows J) t|≤(1:ℤ) := by
      by_cases belongs : t.image Prod.fst=I <;> simp [slice,cap ht,belongs]
    exact (sum_le_sum one).trans (by simpa only [sum_const,nsmul_eq_mul,mul_one] using (Nat.cast_le (α:=ℤ)).mpr (card_le_card cap))
  obtain ⟨F,boundary,geometry,cap⟩ := rooted_boundary_filling univ r (indicatorRows J)
    (fun e he=>by
      rw [indicatorRows_support] at he
      obtain ⟨rank,inj⟩ := typed e he
      exact ⟨mem_powersetCard.mpr ⟨subset_univ _,(card_image_of_injOn inj).trans rank⟩,rfl,inj⟩)
    balanced (fun I _=>bound I) old z (fun i _=>fresh i)
  obtain ⟨D,P,M,op,om,sz⟩ := multiData_of_filling F J old boundary (by simpa only [indicatorRows_support] using geometry)
  exact ⟨D,P,M,op,om,sz.le.trans (by simpa using cap)⟩

end DesignThresholds.PartiteLift
