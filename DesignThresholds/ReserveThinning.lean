module

public import Mathlib.Data.Nat.Choose.Bounds

public import DesignThresholds.VariableBernoulli
public import DesignThresholds.Demand
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Final reserve thinning in §7. A central block has one labelled ordering
of its new vertices and a separately ordered extension at each nonroot face. -/
noncomputable section
namespace DesignThresholds.ReserveThinning
variable {V : Type*} [DecidableEq V]

/-- Other r-faces of a central block through the root. -/
def others (r : ℕ) (e t : Finset V) := (t.powersetCard r).erase e

/-- Physical central blocks whose nonroot faces all lie in X. -/
def central (H X : Finset (Finset V)) (r : ℕ) (e : Finset V) :=
  H.filter fun t => e ∈ t.powersetCard r ∧ others r e t ⊆ X

/-- Physical blocks through f with their whole boundary in X. -/
def extensions (H X : Finset (Finset V)) (r : ℕ) (f : Finset V) :=
  H.filter fun b => f ∈ b.powersetCard r ∧ b.powersetCard r ⊆ X

/-- Weight assigned to one face for the independent thinning. -/
def inclusion (H X : Finset (Finset V)) (r n s : ℕ) (f : Finset V) : ℝ :=
  (extensions H X r f).card / (n:ℝ)^s

/-- The weights automatically vanish outside the surviving reserve. -/
theorem inclusion_eq_zero {H X : Finset (Finset V)} {f : Finset V} (hf : f ∉ X) (r n s : ℕ) :
    inclusion H X r n s f = 0 := by
  have empty : extensions H X r f = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun b hb => by
    obtain ⟨_,hb,inside⟩ := Finset.mem_filter.mp hb
    exact hf (inside hb)
  simp [inclusion,empty]

private theorem extensions_sub_star {H U : Finset (Finset V)} (sub : H ⊆ U)
    (X : Finset (Finset V)) (r : ℕ) (f : Finset V) : extensions H X r f ⊆ star U f := by
  intro t ht
  obtain ⟨ht,hr,_⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨sub ht,(Finset.mem_powersetCard.mp hr).1⟩

private theorem inclusion_bounds {H X : Finset (Finset V)} {r n s : ℕ} {f : Finset V}
    (cap : (extensions H X r f).card ≤ n^s) :
    0 ≤ inclusion H X r n s f ∧ inclusion H X r n s f ≤ 1 := by
  unfold inclusion
  refine ⟨by positivity,?_⟩
  by_cases h : 0 < (n:ℝ)^s
  · apply (div_le_one h).mpr
    exact_mod_cast cap
  · simp [le_antisymm (le_of_not_gt h) (pow_nonneg (Nat.cast_nonneg n) s)]

theorem ordinary_weights {n r s : ℕ} {H X : Finset (Finset (Fin n))}
    (sub : H ⊆ ordinary n (r+s)) {f : Finset (Fin n)} (face : f.card = r) :
    0 ≤ inclusion H X r n s f ∧ inclusion H X r n s f ≤ 1 := by
  apply inclusion_bounds
  apply (Finset.card_le_card (extensions_sub_star sub X r f)).trans
  rw [card_ordinary_star f (by omega), face, Nat.add_sub_cancel_left]
  exact (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left (Nat.sub_le n r) s)

theorem partite_weights {q n r : ℕ} {H X : Finset (Finset (Fin q × Fin n))}
    (sub : H ⊆ partite q n q) {f : Finset (Fin q × Fin n)} (face : f ∈ partite q n r) :
    0 ≤ inclusion H X r n (q-r) f ∧ inclusion H X r n (q-r) f ≤ 1 := by
  apply inclusion_bounds
  exact (Finset.card_le_card (extensions_sub_star sub X r f)).trans_eq (card_partite_face_star face)

/-- All incident r-types have this same weighted projection at the partial
assignment I. Its numerator is the number of full-boundary blocks through I. -/
theorem partite_projection {q n r : ℕ} {H X : Finset (Finset (Fin q × Fin n))}
    (sub : H ⊆ partite q n q) (I : Finset (Fin q × Fin n)) (S : Finset (Fin q))
    (hs : S.card = r) (incident : I.image Prod.fst ⊆ S) :
    (∑ f ∈ star ((partite q n S.card).filter (fun t => t.image Prod.fst = S)) I,
      inclusion H X r n (q-r) f) =
    (degree (H.filter (fun t => t.powersetCard r ⊆ X)) I : ℝ) / (n:ℝ)^(q-r) := by
  let full := H.filter (fun t => t.powersetCard r ⊆ X)
  have incl : full ⊆ partite q n q := (Finset.filter_subset ..).trans sub
  have counts (f : Finset (Fin q × Fin n)) (hf : f.card = r) :
      (extensions H X r f).card = degree full f := by
    apply congrArg Finset.card
    ext t
    simp [full,extensions,Finset.mem_powersetCard,hf,and_assoc,and_comm]
  unfold inclusion
  simp only [div_eq_mul_inv,← Finset.sum_mul]
  congr 1
  rw [← Robust.projection_degree incl S I incident]
  unfold Robust.projection
  push_cast
  apply Finset.sum_congr rfl
  intro f hf
  rw [counts f ((mem_partite.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).1).1.trans hs)]

/-- A physical depth-two choice consists of one central block and a child
block through each of its nonroot faces. -/
abbrev PhysicalTree (H X : Finset (Finset V)) (r : ℕ) (e : Finset V) :=
  Σ t : central H X r e, ∀ f : others r e t.val, extensions H X r f.val

/-- The fiber of orderings over one physical depth-two choice. -/
abbrev Orders {H X : Finset (Finset V)} {r : ℕ} {e : Finset V}
    (s : ℕ) (z : PhysicalTree H X r e) :=
  (Fin s ≃ ↥(z.1.val \ e)) × (∀ f, Fin s ≃ ↥((z.2 f).val \ f.val))

abbrev OrderedTree (H X : Finset (Finset V)) (r s : ℕ) (e : Finset V) :=
  Σ z : PhysicalTree H X r e, Orders s z

/-- The new labels of distinct child blocks are disjoint and avoid the entire
central block. Combined with the orderings, this makes all free labels distinct
and disjoint from the root. -/
def Fresh {H X : Finset (Finset V)} {r s : ℕ} {e : Finset V}
    (a : OrderedTree H X r s e) : Prop :=
  (∀ f, Disjoint ((a.1.2 f).val \ f.val) a.1.1.val) ∧
    Pairwise (fun f g => Disjoint ((a.1.2 f).val \ f.val) ((a.1.2 g).val \ g.val))

/-- Admissible named depth-two assignments for this fixed root. The predicate
can enforce any part restrictions on the ordered central and child labels. -/
def assignments (H X : Finset (Finset V)) (r s : ℕ) (e : Finset V)
    (allowed : OrderedTree H X r s e → Prop) : Finset (OrderedTree H X r s e) := by
  classical
  exact Finset.univ.filter fun a => Fresh a ∧ allowed a

private theorem order_card {f b : Finset V} {r s : ℕ}
    (hmem : f ∈ b.powersetCard r) (hc : b.card = r+s) :
    Fintype.card (Fin s ≃ ↥(b \ f)) = s.factorial := by
  have ⟨sub,size⟩ := Finset.mem_powersetCard.mp hmem
  have eq : Fintype.card (Fin s) = Fintype.card ↥(b \ f) := by
    simp [Finset.card_sdiff_of_subset sub,hc,size]
  simpa using Fintype.card_equiv (Fintype.equivOfCardEq eq)

private theorem others_card {H X : Finset (Finset V)} {r s : ℕ} {e t : Finset V}
    (size : ∀ b ∈ H, b.card = r+s) (ht : t ∈ central H X r e) :
    (others r e t).card = (r+s).choose r-1 := by
  obtain ⟨ht,he,_⟩ := Finset.mem_filter.mp ht
  simp only [others,Finset.card_erase_of_mem he,Finset.card_powersetCard,size t ht]

/-- The ordered fiber over each physical tree has exactly (s!)^d choices.
Injectivity across different branches and part restrictions can only reduce it. -/
theorem orders_per_tree {H X : Finset (Finset V)} {r s : ℕ} {e : Finset V}
    (size : ∀ b ∈ H, b.card = r+s) (z : PhysicalTree H X r e) :
    Fintype.card (Orders s z) = s.factorial^((r+s).choose r) := by
  classical
  have ht := Finset.mem_filter.mp z.1.property
  have child (f : others r e z.1.val) : Fintype.card (Fin s ≃ ↥((z.2 f).val \ f.val)) = s.factorial := by
    obtain ⟨hb,hf,_⟩ := Finset.mem_filter.mp (z.2 f).property
    exact order_card hf (size _ hb)
  have hpos : 0 < (r+s).choose r := Nat.choose_pos (by omega)
  rw [Fintype.card_prod,order_card ht.2.1 (size _ ht.1),Fintype.card_pi]
  simp only [child,Finset.prod_const,Finset.card_univ,Fintype.card_coe,others_card size z.1.property]
  rw [mul_comm,← pow_succ,show (r+s).choose r-1+1 = (r+s).choose r by omega]

/-- Exact unrestricted count, summing over all physical choices of central
and child blocks. -/
theorem ordered_card (H X : Finset (Finset V)) (r s : ℕ) (e : Finset V)
    (size : ∀ b ∈ H, b.card = r+s) :
    Fintype.card (OrderedTree H X r s e) =
      s.factorial^((r+s).choose r) *
        ∑ t ∈ central H X r e, ∏ f ∈ others r e t, (extensions H X r f).card := by
  classical
  have phys : Fintype.card (PhysicalTree H X r e) =
        ∑ t ∈ central H X r e, ∏ f ∈ others r e t, (extensions H X r f).card := by
    rw [Fintype.card_sigma]
    conv_rhs => rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro t _
    rw [Fintype.card_pi]
    simp only [Fintype.card_coe]
    exact Finset.prod_coe_sort (others r e t.val) (fun f => (extensions H X r f).card)
  rw [Fintype.card_sigma]
  simp [orders_per_tree size,phys,mul_comm]

/-- On each subreserve Y the surviving candidates are precisely the physical
central blocks for Y, including roots e outside Y. -/
theorem central_filter {X Y : Finset (Finset V)} (sub : Y ⊆ X)
    (H : Finset (Finset V)) (r : ℕ) (e : Finset V) :
    (central H X r e).filter (fun t => others r e t ⊆ Y) = central H Y r e := by
  ext t
  simp only [central,Finset.mem_filter]
  constructor
  · rintro ⟨⟨ht,he,_⟩,hY⟩
    exact ⟨ht,he,hY⟩
  · rintro ⟨ht,he,hY⟩
    exact ⟨⟨ht,he,hY.trans sub⟩,hY⟩

/-- Expected number of surviving central blocks under independent coordinate
thinning, expressed exactly as a sum over physical child choices. -/
theorem expected_extensions (H X : Finset (Finset V)) (r n s : ℕ) (e : Finset V) :
    VariableBernoulli.expect X (inclusion H X r n s) (fun Y => ((central H Y r e).card : ℝ)) =
        ∑ t ∈ central H X r e, ∏ f ∈ others r e t, inclusion H X r n s f := by
  rw [← VariableBernoulli.expected_count X (inclusion H X r n s) (central H X r e) (others r e)
    (fun _ ht => (Finset.mem_filter.mp ht).2.2)]
  unfold VariableBernoulli.expect
  apply Finset.sum_congr rfl
  intro Y hY
  simp only [central_filter (Finset.mem_powerset.mp hY)]

/-- The number of undamaged injective depth-two assignments gives the
manuscript's lower bound at a fixed root for the actual expected block count. -/
theorem expected_of_undamaged (H X : Finset (Finset V)) (r n s : ℕ) (e : Finset V)
    (size : ∀ b ∈ H, b.card = r+s) (hn : 0 < n)
    (allowed : OrderedTree H X r s e → Prop) {pStar : ℝ}
    (undamaged : pStar/2*(n:ℝ)^(s*((r+s).choose r)) ≤ (assignments H X r s e allowed).card) :
    pStar/(2*(s.factorial:ℝ)^((r+s).choose r))*(n:ℝ)^s ≤
    VariableBernoulli.expect X (inclusion H X r n s) (fun Y => ((central H Y r e).card : ℝ)) := by
  classical
  let d := (r+s).choose r
  have hd : 0 < d := Nat.choose_pos (by omega)
  let phys := ∑ t ∈ central H X r e, ∏ f ∈ others r e t, (extensions H X r f).card
  let expCount := ∑ t ∈ central H X r e, ∏ f ∈ others r e t, inclusion H X r n s f
  have available : (assignments H X r s e allowed).card ≤ s.factorial^d*phys := by
    apply (Finset.card_le_univ _).trans_eq (ordered_card H X r s e size)
  have scaled : expCount*((n:ℝ)^s)^(d-1) = (phys:ℝ) := by
    dsimp only [expCount,phys]
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t ht
    simp only [inclusion,Finset.prod_div_distrib,Finset.prod_const,others_card size ht]
    exact div_mul_cancel₀ _ (by positivity)
  have poweq : (n:ℝ)^(s*d) = ((n:ℝ)^s)^ (d-1) * (n:ℝ)^s := by
    rw [pow_mul,← pow_succ,show d-1+1 = d by omega]
  change pStar/2*(n:ℝ)^(s*d) ≤ _ at undamaged
  rw [poweq] at undamaged
  have facpos : 0 < (s.factorial:ℝ)^d := by positivity
  have divpos : 0 < ((n:ℝ)^s)^(d-1) := by positivity
  have count_bound : ((assignments H X r s e allowed).card:ℝ) ≤ (s.factorial:ℝ)^d*phys := by
    exact_mod_cast available
  rw [← scaled] at count_bound
  rw [expected_extensions]
  change pStar/(2*(s.factorial:ℝ)^d)*(n:ℝ)^s ≤ expCount
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply (le_of_mul_le_mul_right (a := ((n:ℝ)^s)^(d-1)) _ divpos)
  linarith only [undamaged,count_bound]

end DesignThresholds.ReserveThinning
