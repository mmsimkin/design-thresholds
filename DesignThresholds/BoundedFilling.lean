module

public import DesignThresholds.OrdinaryFilling
public import DesignThresholds.WilsonSquare
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-! A uniform bound on signed multiplicities independent of the names of vertices.
It follows from finite classification of the bounded incidence matrices and inputs. -/
noncomputable section
namespace DesignThresholds.Template.Signed
universe u

private def Solves {R C : Type*} [Fintype C] (m : R → C → Bool) (y : R → ℤ) (z : C → ℤ) :=
  ∀ i, (∑ j, if m i j then z j else 0) = y i

/-- Every solvable zero-one integer system of bounded dimensions and bounded
right-hand side has a solution with uniformly bounded total multiplicity. -/
private theorem small_solution (rows cols M : ℕ) :
    ∃ L : ℕ, ∀ {R C : Type*} [Fintype R] [Fintype C], Fintype.card R ≤ rows → Fintype.card C ≤ cols →
      ∀ (m : R → C → Bool) (y : R → ℤ), (∀ i, (y i).natAbs ≤ M) → (∃ z, Solves m y z) →
      ∃ z, Solves m y z ∧ ∑ j, (z j).natAbs ≤ L := by
  classical
  let vals := Finset.Icc (-(M:ℤ)) M
  let Data (r : Fin (rows+1)) (c : Fin (cols+1)) :=
    (Fin r → Fin c → Bool) × (Fin r → ↥vals)
  let Code := Σ r : Fin (rows+1), Σ c : Fin (cols+1), Data r c
  let target (d : Code) (i : Fin d.1) := (d.2.2.2 i).val
  let solution (d : Code) (z : Fin d.2.1 → ℤ) := Solves d.2.2.1 (target d) z
  let pick (d : Code) := if e : ∃ z, solution d z then e.choose else (fun _ => (0:ℤ))
  let cost (d : Code) := ∑ j, (pick d j).natAbs
  refine ⟨Finset.univ.sup cost,?_⟩
  intro R C _ _ hr hc m y bounded solvable
  let r : Fin (rows+1) := ⟨Fintype.card R,by omega⟩
  let c : Fin (cols+1) := ⟨Fintype.card C,by omega⟩
  let e : R ≃ Fin r := Fintype.equivFin R
  let f : C ≃ Fin c := Fintype.equivFin C
  let boundVal (i : R) : ↥vals := ⟨y i,Finset.mem_Icc.mpr (abs_le.mp (by
    rw [← Int.natCast_natAbs]
    exact_mod_cast bounded i))⟩
  let d : Code := ⟨r,c,(fun i j => m (e.symm i) (f.symm j)),fun i => boundVal (e.symm i)⟩
  have existsSol : ∃ z, solution d z := by
    obtain ⟨z,hz⟩ := solvable
    refine ⟨fun j => z (f.symm j),?_⟩
    intro i
    exact (f.symm.sum_comp (fun j => if m (e.symm i) j then z j else 0)).trans (hz (e.symm i))
  have valid : solution d (pick d) := by simpa only [pick,dite_eq_left existsSol] using existsSol.choose_spec
  refine ⟨fun j => pick d (f j),?_,?_⟩
  · intro i
    have eq := valid (e i)
    change (∑ j, if m (e.symm (e i)) (f.symm j) then pick d j else 0) = y (e.symm (e i)) at eq
    rw [Equiv.symm_apply_apply] at eq
    rw [← eq,← f.sum_comp (fun j => if m i (f.symm j) then pick d j else 0)]
    simp
  · exact (f.sum_comp (fun j => (pick d j).natAbs)).le.trans (Finset.le_sup (f := cost) (Finset.mem_univ d))

variable {V : Type u} [DecidableEq V]

/-- Sum of absolute coefficients, counting a signed block once per occurrence. -/
def mass (U : Finset V) (a : ℕ) (z : Weights V) : ℕ := ∑ T ∈ U.powersetCard a, (z T).natAbs

omit [DecidableEq V] in
private theorem bound_rank (U : Finset V) (k : ℕ) : (U.powersetCard k).card ≤ 2^U.card := by
  rw [← Finset.card_powerset]
  exact Finset.card_le_card (fun _ ht => Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp ht).1)

private def on (cols : Finset (Finset V)) (z : ↥cols → ℤ) : Weights V :=
  fun T => if h : T ∈ cols then z ⟨T,h⟩ else 0

private theorem project_on (U : Finset V) (a : ℕ) (cols : Finset (Finset V)) (sub : cols ⊆ U.powersetCard a)
    (z : ↥cols → ℤ) (I : Finset V) :
    project U a (on cols z) I = ∑ j, if I ⊆ j.val then z j else 0 := by
  classical
  rw [project_eq_sum]
  calc
    _ = ∑ T ∈ cols, if I ⊆ T then on cols z T else 0 :=
      (Finset.sum_subset sub fun T _ hT => by simp [on,hT]).symm
    _ = ∑ j : ↥cols, if I ⊆ j.val then on cols z j.val else 0 := (Finset.sum_coe_sort cols _).symm
    _ = _ := Finset.sum_congr rfl fun j _ => by simp [on,j.prop]

/-- A uniform multiplicity bound for every feasible old-restricted filling.
The incidence matrix has at most 2^(oldMax+freshMax) rows and columns. -/
theorem shorten_filling_uniform {a b oldMax freshMax M : ℕ} :
    ∃ L : ℕ, ∀ {V : Type u} [DecidableEq V], ∀ (O W : Finset V), O.card ≤ oldMax → W.card ≤ freshMax → ∀ x : Weights V,
      (∀ T ∈ O.powersetCard b, (x T).natAbs ≤ M) → (∃ z, OldFilling O W a b x z) →
      ∃ z, OldFilling O W a b x z ∧ mass (O ∪ W) a z ≤ L := by
  classical
  let size := 2^(oldMax+freshMax)
  obtain ⟨L,short⟩ := small_solution.{u,u} size size M
  refine ⟨L,?_⟩
  intro V _ O W old enough x bounded existsFill
  let U := O ∪ W
  let rows := U.powersetCard b
  let permitted (B : Finset V) := ∃ S ∈ O.powersetCard b, x S ≠ 0 ∧ B ∩ O ⊆ S
  let cols := (U.powersetCard a).filter permitted
  have sub : cols ⊆ U.powersetCard a := Finset.filter_subset ..
  have universeBound : U.card ≤ oldMax+freshMax := (Finset.card_union_le ..).trans (Nat.add_le_add old enough)
  have cap (k : ℕ) : (U.powersetCard k).card ≤ size := (bound_rank U k).trans (Nat.pow_le_pow_right (by decide) universeBound)
  let incidence (i : ↥rows) (j : ↥cols) := decide (i.val ⊆ j.val)
  let y (i : ↥rows) := extend O x i.val
  obtain ⟨z,hz,legal⟩ := existsFill
  have identical (T : Finset V) (hT : T ∈ U.powersetCard a) :
      z T = on cols (fun j => z j.val) T := by
    by_cases h : T ∈ cols
    · simp [on,h]
    · have zero : z T = 0 := by_contra fun nz => h (Finset.mem_filter.mpr ⟨hT,legal T hT nz⟩)
      simp [on,h,zero]
  have existsSol : ∃ c, Solves incidence y c := by
    refine ⟨fun j => z j.val,?_⟩
    intro i
    rw [show y i = project U a z i.val from (hz i.val i.prop).symm]
    have replace : project U a z i.val = project U a (on cols (fun j => z j.val)) i.val :=
      Finset.sum_congr rfl (fun T ht => identical T (Finset.mem_filter.mp ht).1)
    rw [replace,project_on U a cols sub]
    simp [incidence]
  have smallY (i : ↥rows) : (y i).natAbs ≤ M := by
    by_cases h : i.val ⊆ O
    · simpa only [y,extend,ite_eq_left h] using bounded i (Finset.mem_powersetCard.mpr ⟨h,(Finset.mem_powersetCard.mp i.prop).2⟩)
    · simp [y,extend,h]
  obtain ⟨c,sol,budget⟩ := short (R := ↥rows) (C := ↥cols) (by simpa [rows] using cap b)
    (by simpa only [Fintype.card_coe] using (Finset.card_le_card sub).trans (cap a)) incidence y smallY existsSol
  refine ⟨on cols c,⟨?_,?_⟩,?_⟩
  · intro T hT
    rw [project_on U a cols sub]
    simpa only [incidence,decide_eq_true_eq,y] using sol ⟨T,hT⟩
  · intro T _ nz
    by_cases h : T ∈ cols
    · exact (Finset.mem_filter.mp h).2
    · exact (nz (dite_eq_right h)).elim
  · have reduce : mass U a (on cols c) = ∑ T ∈ cols, (on cols c T).natAbs :=
      (Finset.sum_subset sub (fun T _ h => by simp [on,h])).symm
    rw [reduce,← Finset.sum_coe_sort]
    simpa [on] using budget

/-- Specialization to fixed label types. -/
theorem shorten_filling {a b oldMax freshMax M : ℕ} :
    ∃ L : ℕ, ∀ (O W : Finset V), O.card ≤ oldMax → W.card ≤ freshMax → ∀ x : Weights V,
      (∀ T ∈ O.powersetCard b, (x T).natAbs ≤ M) → (∃ z, OldFilling O W a b x z) →
      ∃ z, OldFilling O W a b x z ∧ mass (O ∪ W) a z ≤ L := by
  obtain ⟨L,short⟩ := shorten_filling_uniform.{u} (a := a) (b := b) (oldMax := oldMax) (freshMax := freshMax) (M := M)
  exact ⟨L,short⟩

/-- Bounded old-respecting fillings from the inclusion-lattice characterization.
Both the multiplicity cap L and the fresh-vertex count N precede the input. -/
theorem bounded_old_filling_of_wilson (wilson : WilsonInput V) {a b : ℕ} (ab : b < a) (oldMax M : ℕ) :
    ∃ N L : ℕ, ∀ O W : Finset V, O.card ≤ oldMax → Disjoint O W → W.card = N →
      ∀ x : Weights V, Divisible O a b x → (∀ T ∈ O.powersetCard b, (x T).natAbs ≤ M) →
      ∃ z, OldFilling O W a b x z ∧ mass (O ∪ W) a z ≤ L := by
  obtain ⟨N,fill⟩ := old_filling wilson ab
  obtain ⟨L,short⟩ := shorten_filling (V := V) (a := a) (b := b) (oldMax := oldMax) (freshMax := N) (M := M)
  exact ⟨N,L,fun O W old dis big x div bounded => short O W old big.le x bounded (fill O W dis big.ge x div)⟩

/-- Wilson's ordinary inclusion-lattice sufficiency on at least a+b vertices,
proved from the square inverse and deletion of one vertex. -/
theorem complete_integer_filling (U : Finset V) {a b : ℕ} (ab : b < a) (large : a+b ≤ U.card) :
    WilsonAt U a b :=
  wilson_of_square (fun a b _ hab W sz x div => square_filling W a b x sz hab.le div) U ab large

/-- The threshold for ordinary signed fillings may be taken to be a+b. -/
theorem wilson_proved : WilsonInput V := fun a b _ ab =>
  ⟨a+b,fun U big => complete_integer_filling U ab big⟩

/-- Bounded integer fillings respecting old subsets, with no external lattice
input. Exactly a+b fresh labels suffice. L bounds all signed occurrences. -/
theorem bounded_old_filling_uniform {a b : ℕ} (ab : b < a) (oldMax M : ℕ) :
    ∃ L : ℕ, ∀ {V : Type u} [DecidableEq V], ∀ O W : Finset V, O.card ≤ oldMax → Disjoint O W → W.card = a+b →
      ∀ x : Weights V, Divisible O a b x → (∀ T ∈ O.powersetCard b, (x T).natAbs ≤ M) →
      ∃ z, OldFilling O W a b x z ∧ mass (O ∪ W) a z ≤ L := by
  obtain ⟨L,short⟩ := shorten_filling_uniform.{u} (a := a) (b := b) (oldMax := oldMax) (freshMax := a+b) (M := M)
  refine ⟨L,?_⟩
  intro V _ O W old dis big x div bounded
  apply short O W old big.le x bounded
  apply old_filling_at O W dis ab.le _ x div
  intro c cb
  exact complete_integer_filling W (by omega) (by omega)

/-- Specialization to fixed label types. -/
theorem bounded_old_filling {a b : ℕ} (ab : b < a) (oldMax M : ℕ) :
    ∃ L : ℕ, ∀ O W : Finset V, O.card ≤ oldMax → Disjoint O W → W.card = a+b →
      ∀ x : Weights V, Divisible O a b x → (∀ T ∈ O.powersetCard b, (x T).natAbs ≤ M) →
      ∃ z, OldFilling O W a b x z ∧ mass (O ∪ W) a z ≤ L := by
  obtain ⟨L,fill⟩ := bounded_old_filling_uniform.{u} ab oldMax M
  exact ⟨L,fill⟩

end DesignThresholds.Template.Signed
