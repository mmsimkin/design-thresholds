module

public import DesignThresholds.ColorConcentration
public import DesignThresholds.PatternEstimates
public import Mathlib.Data.Fintype.Perm

@[expose] public section

/-! The joint colour/mask/reserve experiment of §6. Each physical face has
one outcome. Prescribed colour requirements and reserve requirements can be
evaluated on the same draw. -/
noncomputable section
open scoped Classical
namespace DesignThresholds.Mask
open Bulk.Product Finset
variable {E C A : Type*} [Fintype E] [DecidableEq E] [Fintype C] [DecidableEq C]

/-- None is an unused face, some none is reserved, and some (some c)
is a mask face of colour c. -/
abbrev Outcome (C : Type*) := Option (Option C)

def weight (μ ρ : ℝ) : Outcome C → ℝ
  | none => 1-μ-ρ
  | some none => ρ
  | some (some _) => μ/Fintype.card C

def law (E C : Type*) [Fintype C] (μ ρ : ℝ) (μn : 0≤μ) (ρn : 0≤ρ) (room : μ+ρ≤1)
    (nonempty : 0<Fintype.card C) : Law (fun _ : E => Outcome C) where
  p _ := weight μ ρ
  nonneg _ o := by
    rcases o with _|(_|c)
    · dsimp [weight]; linarith
    · exact ρn
    · exact div_nonneg μn (Nat.cast_nonneg _)
  total _ := by
    rw [Fintype.sum_option,Fintype.sum_option]
    simp only [weight,sum_const,card_univ,nsmul_eq_mul]
    field_simp [Nat.cast_ne_zero.mpr nonempty.ne']
    ring

def reserve (x : E→Outcome C) := univ.filter (fun i => x i=some none)
def colorClass (x : E→Outcome C) (c : C) := univ.filter (fun i => x i=some (some c))

omit [DecidableEq E] [Fintype C] in
theorem disjoint_reserve (x : E→Outcome C) (c : C) : Disjoint (reserve x) (colorClass x c) := by
  apply disjoint_left.mpr
  intro i hi hc
  have bad := (mem_filter.mp hi).2.symm.trans (mem_filter.mp hc).2
  cases bad

omit [DecidableEq E] [Fintype C] in
theorem distinct_classes (x : E→Outcome C) {a b : C} (ne : a≠b) :
    Disjoint (colorClass x a) (colorClass x b) := by
  apply disjoint_left.mpr
  intro i hi hj
  exact ne (Option.some.inj (Option.some.inj ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)))

variable {μ ρ : ℝ} (μn : 0≤μ) (ρn : 0≤ρ) (room : μ+ρ≤1) (inh : 0<Fintype.card C)
include μn ρn room inh

omit [DecidableEq C] in
/-- Tests may prescribe colours on some faces and reserve membership on
others. Their exact probability does not require independence of colour and
reserve on a single face. -/
theorem prescribed (colored reserved : Finset E) (color : E→C) (apart : Disjoint colored reserved) :
    prob (law E C μ ρ μn ρn room inh) (fun x =>
      (∀ i∈colored, x i=some (some (color i))) ∧ ∀ i∈reserved, x i=some none) =
      (μ/Fintype.card C)^colored.card*ρ^reserved.card := by
  classical
  let allow (i : E) : Finset (Outcome C) := if i∈colored then {some (some (color i))} else {some none}
  have out (i) (h : i∈reserved) : i∉colored := fun hc => disjoint_left.mp apart hc h
  have eq (x : E→Outcome C) : ((∀ i∈colored,x i=some (some (color i))) ∧ ∀ i∈reserved,x i=some none) ↔
      cylinder (colored∪reserved) allow x := by
    constructor
    · rintro ⟨hc,hr⟩ i hi
      rcases mem_union.mp hi with c|r
      · simp [allow,c,hc i c]
      · simp [allow,out i r,hr i r]
    · intro tests
      exact ⟨fun i hi => by simpa [allow,hi] using tests i (mem_union_left _ hi),
        fun i hi => by simpa [allow,out i hi] using tests i (mem_union_right _ hi)⟩
  rw [show (fun x : E→Outcome C => (∀ i∈colored,x i=some (some (color i))) ∧ ∀ i∈reserved,x i=some none) =
    cylinder (colored∪reserved) allow from funext (fun x => propext (eq x)),prob_cylinder,cylinderMass,prod_union apart]
  congr 1
  · exact (prod_congr rfl (fun i hi => by simp [allow,hi,law,weight])).trans (prod_const _)
  · exact (prod_congr rfl (fun i hi => by simp [allow,out i hi,law,weight])).trans (prod_const _)

theorem reserve_atom (R : Finset E) :
    prob (law E C μ ρ μn ρn room inh) (fun x => reserve x=R) = Bernoulli.weight univ R ρ := by
  classical
  let allow (i : E) : Finset (Outcome C) := if i∈R then {some none} else univ.erase (some none)
  have eq (x : E→Outcome C) : reserve x=R ↔ cylinder univ allow x := by
    constructor
    · intro h i _
      have bit : (x i=some none) ↔ i∈R := by simpa [reserve] using (Finset.ext_iff.mp h i)
      by_cases hr : i∈R <;> simp [allow,hr,bit]
    · intro h
      ext i
      have hi := h i (mem_univ _)
      by_cases hr : i∈R <;> simpa [allow,reserve,hr] using hi
  rw [show (fun x : E→Outcome C => reserve x=R)=cylinder univ allow from funext (fun x => propext (eq x)),
    prob_cylinder,cylinderMass,←prod_sdiff (s₁:=R) (s₂:=univ) (subset_univ _)]
  let L := law E C μ ρ μn ρn room inh
  have tot (i : E) : ∑ o∈univ.erase (some none),L.p i o = 1-ρ := by
    have sum := add_sum_erase univ (L.p i) (mem_univ (some none))
    rw [L.total] at sum
    change ρ+_ = 1 at sum
    linarith
  have miss := prod_congr (s₁:=univ \ R) (s₂:=univ \ R) rfl (fun i hi =>
    show (∑ o∈allow i,L.p i o)=1-ρ by simpa only [allow,ite_eq_right (mem_sdiff.mp hi).2] using tot i)
  have yes := prod_congr (s₁:=R) (s₂:=R) rfl (fun i hi => show (∑ o∈allow i,L.p i o)=ρ by simp [allow,hi,L,law,weight])
  change _*_=_
  rw [miss,yes,prod_const,prod_const]
  simp [Bernoulli.weight,mul_comm]

omit μn ρn room inh in
/-- Any event stated in the existing Bernoulli reserve language has its
original probability in the joint categorical experiment. -/
theorem reserve_events (μn : 0≤μ) (ρn : 0≤ρ) (room : μ+ρ≤1) (inh : 0<Fintype.card C)
    (event : Finset E→Prop) :
    prob (law E C μ ρ μn ρn room inh) (fun x => event (reserve x)) = Bernoulli.prob univ ρ event := by
  classical
  let L := law E C μ ρ μn ρn room inh
  let term (x : E→Outcome C) := if event (reserve x) then ∏ i,L.p i (x i) else 0
  change (∑ x,term x)=_
  rw [←sum_fiberwise (s:=univ) (g:=reserve) (f:=term)]
  unfold Bernoulli.prob
  rw [show (univ : Finset E).powerset=univ from by simp]
  rw [sum_filter]
  apply sum_congr rfl
  intro H _
  rw [sum_filter]
  by_cases eh : event H
  · simp only [ite_eq_left eh]
    rw [←reserve_atom μn ρn room inh H]
    apply sum_congr rfl
    intro x _
    by_cases h : reserve x=H <;> simp [term,h,eh,L]
  · rw [ite_eq_right eh]
    apply sum_eq_zero
    intro x _
    by_cases h : reserve x=H <;> simp [h,term,eh]

end DesignThresholds.Mask
