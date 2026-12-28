module

public import DesignThresholds.SignedProjection
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-! An integer right inverse of the inclusion matrix at n=a+b, on divisible arrays. -/
namespace DesignThresholds.Template.Signed
variable {V : Type*} [DecidableEq V]

private theorem alternating (R T : Finset V) (z : ℤ) :
    (∑ I ∈ R.powerset, (-1:ℤ)^I.card * (if I ⊆ T then z else 0)) =
      if R ∩ T = ∅ then z else 0 := by
  classical
  have eq : R.powerset.filter (· ⊆ T) = (R ∩ T).powerset := by
    ext I
    simp [Finset.subset_inter_iff]
  simp_rw [mul_ite,mul_zero,← Finset.sum_filter]
  rw [eq,← Finset.sum_mul,Finset.sum_powerset_neg_one_pow_card]
  split <;> simp

private theorem isolate_row (U S : Finset V) (b : ℕ) (x : Weights V) (row : S ∈ U.powersetCard b) :
    (∑ I ∈ (U \ S).powerset, (-1:ℤ)^I.card * project U b x I) = x S := by
  classical
  simp_rw [project_eq_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single S]
  · rw [alternating]; simp
  · intro T hT ne
    obtain ⟨tu,tSize⟩ := Finset.mem_powersetCard.mp hT
    have miss : ¬ T ⊆ S := fun ss => ne (Finset.eq_of_subset_of_card_le ss ((Finset.mem_powersetCard.mp row).2.trans tSize.symm).le)
    obtain ⟨v,vt,vs⟩ := Finset.not_subset.mp miss
    rw [alternating,ite_eq_right (Finset.ne_empty_iff_nonempty.mpr ⟨v,Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨tu vt,vs⟩,vt⟩⟩)]
  · exact fun h => (h row).elim

private theorem avoiding (U S I : Finset V) (a : ℕ) (hu : I ⊆ U) :
    (star (U.powersetCard a) S).filter (I ⊆ U \ ·) = star ((U \ I).powersetCard a) S := by
  classical
  ext T
  simp only [star,Finset.mem_filter,Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨⟨tu,sz⟩,st⟩,outside⟩
    exact ⟨⟨fun v hv => Finset.mem_sdiff.mpr ⟨tu hv,fun vi => (Finset.mem_sdiff.mp (outside vi)).2 hv⟩,sz⟩,st⟩
  · rintro ⟨⟨tu,sz⟩,st⟩
    exact ⟨⟨⟨tu.trans Finset.sdiff_subset,sz⟩,st⟩,fun v vi =>
      Finset.mem_sdiff.mpr ⟨hu vi,fun vt => (Finset.mem_sdiff.mp (tu vt)).2 vi⟩⟩

/-- At order a+b the complementary b-sets index candidate a-blocks. Inclusion–exclusion
recovers every prescribed row over the integers; the congruences supply the quotients. -/
theorem square_filling (U : Finset V) (a b : ℕ) (x : Weights V) (size : U.card = a+b)
    (ba : b ≤ a) (div : Divisible U a b x) :
    ∃ w : Weights V, ∀ S ∈ U.powersetCard b, project U a w S = x S := by
  classical
  let denominator (I : Finset V) : ℤ := (a-I.card).choose (b-I.card)
  let quotient (I : Finset V) := if I.card ≤ b then project U b x I / denominator I else 0
  let w (T : Finset V) := ∑ I ∈ (U \ T).powerset, (-1:ℤ)^I.card * quotient I
  refine ⟨w,?_⟩
  intro S hs
  obtain ⟨su,sSize⟩ := Finset.mem_powersetCard.mp hs
  rw [← isolate_row U S b x hs]
  unfold project
  have rowSum (T : Finset V) (ht : T ∈ star (U.powersetCard a) S) :
      w T = ∑ I ∈ (U \ S).powerset, if I ⊆ U \ T then (-1:ℤ)^I.card * quotient I else 0 := by
    dsimp only [w]
    rw [← Finset.sum_filter]
    congr 1
    ext I
    simp only [Finset.mem_powerset,Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.trans (fun v hv => Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp hv).1,fun vs => (Finset.mem_sdiff.mp hv).2 ((Finset.mem_filter.mp ht).2 vs)⟩),h⟩
    · exact And.right
  rw [Finset.sum_congr rfl rowSum,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro I hi
  have sub := Finset.mem_powerset.mp hi
  have iu := sub.trans Finset.sdiff_subset
  have si : S ⊆ U \ I := fun v vs => Finset.mem_sdiff.mpr ⟨su vs,fun vi => (Finset.mem_sdiff.mp (sub vi)).2 vs⟩
  rw [← Finset.sum_filter, avoiding U S I a iu,Finset.sum_const,nsmul_eq_mul]
  rw [card_star_powersetCard _ _ si (sSize ▸ ba),Finset.card_sdiff_of_subset iu,size,sSize]
  by_cases ib : I.card ≤ b
  · have symm : (a+b-I.card-b).choose (a-b) = (a-I.card).choose (b-I.card) := by
      rw [show a+b-I.card-b = a-I.card by omega]
      exact Nat.choose_symm_of_eq_add (by omega)
    have divides : denominator I ∣ project U b x I := by
      rcases lt_or_eq_of_le ib with low | eq
      · exact div I iu low
      · simp [denominator,eq]
    rw [symm]
    change denominator I * ((-1:ℤ)^I.card * quotient I) = _
    rw [mul_left_comm,show quotient I = project U b x I / denominator I by simp [quotient,ib],
      mul_comm (denominator I),Int.ediv_mul_cancel divides]
    rfl
  · have emp : star (U.powersetCard b) I = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro T ht
      obtain ⟨hb,it⟩ := Finset.mem_filter.mp ht
      exact ib ((Finset.card_le_card it).trans_eq (Finset.mem_powersetCard.mp hb).2)
    simp [quotient,ib,emp]
end DesignThresholds.Template.Signed
