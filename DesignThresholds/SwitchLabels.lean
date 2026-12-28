module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Powerset

@[expose] public section

/-! Simultaneous separation of the polynomial arms in Lemma 8. -/
noncomputable section
namespace DesignThresholds.Switch

variable {F : Type*} [Field F]

/-- A nonzero linear observable on a finite vector space vanishes on exactly
one field-cardinality fraction of its inputs. -/
theorem linear_zero_count [Fintype F] {M : Type*} [Fintype M] [AddCommGroup M] [Module F M]
    [DecidableEq F] (L : M →ₗ[F] F) {w : M} (hw : L w ≠ 0) :
    (Finset.univ.filter (fun z : M => L z = 0)).card * Fintype.card F = Fintype.card M := by
  classical
  let t := (L w)⁻¹ • w
  have ht : L t = 1 := by simp [t,hw]
  rw [← Finset.card_univ (α := F), ← Finset.card_product, ← Finset.card_univ (α := M)]
  apply Finset.card_bij' (fun p _ => p.1 + p.2 • t) (fun z _ => (z - L z • t, L z))
  · intro z _
    exact Finset.mem_univ _
  · intro z _
    simp [ht]
  · intro z hz
    have h := (Finset.mem_filter.mp (Finset.mem_product.mp hz).1).2
    simp [ht,h]
  · intro z _
    simp

/-- Fewer than |F| nonzero homogeneous linear forms can be avoided
simultaneously. Forms that are identically zero impose no constraint. -/
theorem exists_avoiding_forms [Fintype F] {M T : Type*} [Fintype M] [AddCommGroup M] [Module F M]
    (checks : Finset T) (L : T → M →ₗ[F] F) (small : checks.card < Fintype.card F) :
    ∃ z : M, ∀ i ∈ checks, (∃ w, L i w ≠ 0) → L i z ≠ 0 := by
  classical
  let active := checks.filter (fun i => ∃ w, L i w ≠ 0)
  let bad := fun i => Finset.univ.filter (fun z => L i z = 0)
  have hcount (i : T) (hi : i ∈ active) : (bad i).card * Fintype.card F = Fintype.card M := by
    obtain ⟨w,hw⟩ := (Finset.mem_filter.mp hi).2
    exact linear_zero_count (L i) hw
  have cap : ((active.biUnion bad).card * Fintype.card F) ≤ active.card * Fintype.card M := calc
    _ ≤ (∑ i ∈ active, (bad i).card) * Fintype.card F := Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = _ := by rw [Finset.sum_mul, Finset.sum_const_nat hcount]
  have hlt : (active.biUnion bad).card < (Finset.univ : Finset M).card := by
    have fewer := (Finset.card_le_card (show active ⊆ checks from Finset.filter_subset _ _)).trans_lt small
    have lt := cap.trans_lt (Nat.mul_lt_mul_of_pos_right fewer (Fintype.card_pos (α := M)))
    rw [Nat.mul_comm (Fintype.card F) (Fintype.card M)] at lt
    exact Nat.lt_of_mul_lt_mul_right lt
  obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨z,fun i hi hn hbad => hz (Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hn⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hbad⟩⟩)⟩

private theorem interpolate_spike {q : ℕ} (I : Finset (Fin q)) (x : Fin q → F) (i : Fin q) :
    Lagrange.interpolate I x (Pi.single i 1) = if i ∈ I then Lagrange.basis I x i else 0 := by
  classical
  rw [Lagrange.interpolate_apply]
  simp only [Pi.single_apply, apply_ite, Polynomial.C_1, Polynomial.C_0, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq']
  split <;> simp_all

/-- Every interpolation coefficient on its support is nonzero at any node
outside that support. The empty product gives coefficient 1 in rank one. -/
theorem basis_eval_ne_zero {q : ℕ} (x : Fin q → F) (hx : Function.Injective x)
    {I : Finset (Fin q)} {i j : Fin q} (hj : j ∉ I) :
    (Lagrange.basis I x i).eval (x j) ≠ 0 := by
  rw [Lagrange.basis, Polynomial.eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro t ht
  obtain ⟨hti,htI⟩ := Finset.mem_erase.mp ht
  have hji : x j ≠ x t := fun h => hj (hx h ▸ htI)
  have hit : x i ≠ x t := fun h => hti (hx h).symm
  simp [Lagrange.basisDivisor,sub_ne_zero.mpr hji,sub_ne_zero.mpr hit]

private def armEval {q : ℕ} (x : Fin q → F) (I : Finset (Fin q)) (j : Fin q) : (Fin q → F) →ₗ[F] F :=
  (Polynomial.leval (x j)).comp (Lagrange.interpolate I x)

private theorem root_form_nonzero {q : ℕ} (x : Fin q → F) {I : Finset (Fin q)} {j : Fin q}
    (hj : j ∉ I) : ∃ z, (armEval x I j - (LinearMap.proj j : (Fin q → F) →ₗ[F] F)) z ≠ 0 := by
  refine ⟨Pi.single j 1, ?_⟩
  change (Lagrange.interpolate I x _).eval (x j) - (Pi.single j (1:F) : Fin q → F) j ≠ 0
  rw [interpolate_spike, ite_eq_right hj]
  simp

private theorem pair_form_nonzero {q : ℕ} (x : Fin q → F) (hx : Function.Injective x)
    {I I' : Finset (Fin q)} (hcard : I.card = I'.card) (hne : I ≠ I') {j : Fin q} (hj : j ∉ I) :
    ∃ z, (armEval x I j - armEval x I' j) z ≠ 0 := by
  have hsub : ¬ I ⊆ I' := fun h => hne (Finset.eq_of_subset_of_card_le h hcard.ge)
  obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp hsub
  refine ⟨Pi.single i 1, ?_⟩
  change (Lagrange.interpolate I x _).eval (x j) - (Lagrange.interpolate I' x _).eval (x j) ≠ 0
  rw [interpolate_spike,interpolate_spike,ite_eq_left hi,ite_eq_right hi',Polynomial.eval_zero,sub_zero]
  exact basis_eval_ne_zero x hx hj

/-- Simultaneously, every interpolant uses fresh labels off its defining
r-set, and distinct arm interpolants give different fresh labels in each
shared outside part. The field threshold depends only on q and r. -/
theorem exists_separated_labels [Fintype F] {q r : ℕ} (x : Fin q → F) (hx : Function.Injective x)
    (large : q*(q.choose r + (q.choose r)^2) < Fintype.card F) :
    ∃ z : Fin q → F,
      (∀ I : Finset (Fin q), I.card = r → ∀ j ∉ I, (Lagrange.interpolate I x z).eval (x j) ≠ z j) ∧
      (∀ I I' : Finset (Fin q), I.card = r → I'.card = r → I ≠ I' → ∀ j ∉ I, j ∉ I' →
        (Lagrange.interpolate I x z).eval (x j) ≠ (Lagrange.interpolate I' x z).eval (x j)) := by
  classical
  let faces := (Finset.univ : Finset (Fin q)).powersetCard r
  let labels := Fin q × Sum (↥faces) (↥faces × ↥faces)
  let form : labels → (Fin q → F) →ₗ[F] F := fun a => a.2.elim
    (fun I : ↥faces => armEval x I.val a.1 - LinearMap.proj a.1)
    (fun IJ : ↥faces × ↥faces => armEval x IJ.1.val a.1 - armEval x IJ.2.val a.1)
  have count : Fintype.card labels = q*(q.choose r + (q.choose r)^2) := by
    simp [labels,faces,sq]
  obtain ⟨z,hz⟩ := exists_avoiding_forms (Finset.univ : Finset labels) form (by rw [Finset.card_univ,count]; exact large)
  have indexed (I : Finset (Fin q)) (hi : I.card = r) : I ∈ faces :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hi⟩
  refine ⟨z,?_,?_⟩
  · intro I hi j hj
    let t : labels := (j,Sum.inl ⟨I,indexed I hi⟩)
    exact sub_ne_zero.mp (hz t (Finset.mem_univ _) (root_form_nonzero x hj))
  · intro I J hI hJ hne j hj _
    let t : labels := (j,Sum.inr (⟨I,indexed I hI⟩,⟨J,indexed J hJ⟩))
    exact sub_ne_zero.mp (hz t (Finset.mem_univ _) (pair_form_nonzero x hx (hI.trans hJ.symm) hne hj))

end DesignThresholds.Switch
