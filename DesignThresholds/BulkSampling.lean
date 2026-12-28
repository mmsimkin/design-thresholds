module

public import DesignThresholds.BulkCounts
public import DesignThresholds.VariableBernoulli

@[expose] public section

/-! The §2 auxiliary sample distinguishes absence, a present unused physical
block, and a present block supplying exactly one labelled action. -/
noncomputable section
open Classical
namespace DesignThresholds.Bulk

abbrev Outcome (A : Type*) := Bool × Option (Option A)

structure ActionWeights {E : Type*} (A : E → Type*) [∀ i, Fintype (A i)] where
  main : E → ℝ
  aux : E → ℝ
  action : ∀ i, A i → ℝ
  main_mem : ∀ i, 0 ≤ main i ∧ main i ≤ 1
  aux_mem : ∀ i, 0 ≤ aux i ∧ aux i ≤ 1
  nonneg : ∀ i a, 0 ≤ action i a
  budget : ∀ i, ∑ a, action i a ≤ aux i

namespace ActionWeights
variable {E : Type*} {A : E → Type*} [∀ i, Fintype (A i)] (W : ActionWeights A)

def bitMass (p : ℝ) (b : Bool) := if b then p else 1-p

def auxMass (i : E) : Option (Option (A i)) → ℝ
  | none => 1-W.aux i
  | some none => W.aux i-∑ a,W.action i a
  | some (some a) => W.action i a

def law : Product.Law (fun i => Outcome (A i)) where
  p i v := bitMass (W.main i) v.1 * W.auxMass i v.2
  nonneg i v := by
    apply mul_nonneg
    · rcases v with ⟨b,o⟩; cases b <;> simp [bitMass,(W.main_mem i).1,(W.main_mem i).2]
    · rcases v with ⟨_,_ | _ | a⟩
      · exact sub_nonneg.mpr (W.aux_mem i).2
      · exact sub_nonneg.mpr (W.budget i)
      · exact W.nonneg i _
  total i := by
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [← Finset.mul_sum,Fintype.sum_option,auxMass,bitMass,Bool.false_eq_true,if_false,if_true]
    ring

/-- Exact probability of a single pair of physical flags at a block, after
forgetting which action was supplied. -/
theorem flag_mass (i : E) (b c : Bool) :
    ∑ v : Outcome (A i), (if v.1=b ∧ v.2.isSome=c then W.law.p i v else 0) =
      bitMass (W.main i) b*bitMass (W.aux i) c := by
  cases b <;> cases c <;> rw [Fintype.sum_prod_type,Fintype.sum_bool] <;>
    simp [Fintype.sum_option,law,auxMass,bitMass,← Finset.mul_sum]

/-- Each action has its assigned unconditional probability, including when the
physical main block is simultaneously present. -/
theorem action_mass (i : E) (accepted : Finset (A i)) :
    ∑ v : Outcome (A i), (if ∃ a ∈ accepted, v.2 = some (some a) then W.law.p i v else 0) =
      ∑ a ∈ accepted,W.action i a := by
  classical
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [Fintype.sum_option]
  simp [law,auxMass,bitMass,← Finset.mul_sum]
  ring

variable [Fintype E] [DecidableEq E]

def mainSample (x : ∀ i, Outcome (A i)) := Finset.univ.filter (fun i => (x i).1 = true)
def auxSample (x : ∀ i, Outcome (A i)) := Finset.univ.filter (fun i => (x i).2.isSome = true)

private theorem weight_bits (p : E → ℝ) (H : Finset E) :
    (∏ i, bitMass (p i) (decide (i ∈ H))) = VariableBernoulli.weight Finset.univ H p := by
  classical
  simp only [bitMass,decide_eq_true_eq,Finset.prod_ite,Finset.filter_mem_eq_inter,Finset.univ_inter,
    VariableBernoulli.weight,Finset.sdiff_eq_filter]

/-- Exact joint law of the physical samples. In particular, the event that a
block is available for repair excludes the entire auxiliary sample, including
a block present there that did not supply an action. -/
theorem physical_law (M P : Finset E) :
    Product.prob W.law (fun x => mainSample x=M ∧ auxSample x=P) =
      VariableBernoulli.weight Finset.univ M W.main * VariableBernoulli.weight Finset.univ P W.aux := by
  classical
  let allowed (i : E) := (Finset.univ : Finset (Outcome (A i))).filter
    (fun v => v.1=decide (i∈M) ∧ v.2.isSome=decide (i∈P))
  have flags (b : Bool) (i : E) (S : Finset E) : (b=true ↔ i∈S) ↔ b=decide (i∈S) := by
    cases b <;> by_cases h : i∈S <;> simp [h]
  have eq (x : ∀ i, Outcome (A i)) : (mainSample x=M ∧ auxSample x=P) ↔ Product.cylinder Finset.univ allowed x := by
    constructor
    · rintro ⟨m,p⟩ i _
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,(flags ..).mp ?_,(flags ..).mp ?_⟩
      · rw [← m]; simp [mainSample]
      · rw [← p]; simp [auxSample]
    · intro h
      have state (i) := (Finset.mem_filter.mp (h i (Finset.mem_univ _))).2
      constructor
      · ext i
        simpa [mainSample] using (flags ..).mpr (state i).1
      · ext i
        simpa [auxSample] using (flags ..).mpr (state i).2
  have ee : (fun x => mainSample x=M ∧ auxSample x=P) = Product.cylinder Finset.univ allowed :=
    funext fun x => propext (eq x)
  rw [ee,Product.prob_cylinder,Product.cylinderMass]
  have p (i) : ∑ v ∈ allowed i,W.law.p i v = bitMass (W.main i) (decide (i∈M))*bitMass (W.aux i) (decide (i∈P)) := by
    simpa [allowed,Finset.sum_filter] using W.flag_mass i (decide (i∈M)) (decide (i∈P))
  simp_rw [p]
  rw [Finset.prod_mul_distrib,weight_bits,weight_bits]


/-- Forgetting all labels recovers the independent product of the two
physical sample laws for every event involving those samples. -/
theorem physical_events (event : Finset E → Finset E → Prop) :
    Product.prob W.law (fun x => event (mainSample x) (auxSample x)) =
      ∑ M : Finset E, ∑ P : Finset E, if event M P then
        VariableBernoulli.weight Finset.univ M W.main*VariableBernoulli.weight Finset.univ P W.aux else 0 := by
  classical
  let pair (x : ∀ i, Outcome (A i)) := (mainSample x,auxSample x)
  let atom (x : ∀ i, Outcome (A i)) := ∏ i,W.law.p i (x i)
  let summand (x : ∀ i, Outcome (A i)) := if event (pair x).1 (pair x).2 then atom x else 0
  have h := (Finset.sum_fiberwise Finset.univ pair summand).symm
  rw [Fintype.sum_prod_type] at h
  apply h.trans
  apply Finset.sum_congr rfl
  intro M _
  apply Finset.sum_congr rfl
  intro P _
  rw [Finset.sum_filter]
  have eq (x) : (if pair x=(M,P) then summand x else 0) =
      (if event M P then (if mainSample x=M ∧ auxSample x=P then atom x else 0) else 0) := by
    by_cases a : mainSample x=M ∧ auxSample x=P
    · simp [pair,summand,a]
    · have ne : pair x ≠ (M,P) := fun h => a ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
      simp [ne,a]
  simp_rw [eq]
  by_cases b : event M P
  · simp only [ite_eq_left b]
    apply Eq.trans _ (W.physical_law M P)
    unfold Product.prob
    apply Finset.sum_congr rfl
    intro x _
    by_cases q : mainSample x=M ∧ auxSample x=P <;> simp [q,atom]
  · simp [b]

omit [DecidableEq E] in
/-- Candidates for main repair require the pair of flags (true,false). -/
theorem available_mean (eligible : E → Prop) :
    Product.countMean W.law (fun i => Finset.univ.filter (fun v =>
      eligible i ∧ v.1=true ∧ v.2.isSome=false)) =
      ∑ i, if eligible i then W.main i*(1-W.aux i) else 0 := by
  classical
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : eligible i
  · simpa [Finset.sum_filter,h,bitMass] using W.flag_mass i true false
  · simp [h]

omit [DecidableEq E] in
/-- Ordinary and reserve labels use their raw unconditional action weights. -/
theorem action_mean (accept : ∀ i, Finset (A i)) :
    Product.countMean W.law (fun i => Finset.univ.filter (fun v =>
      ∃ a ∈ accept i, v.2=some (some a))) = ∑ i, ∑ a ∈ accept i,W.action i a := by
  classical
  exact Finset.sum_congr rfl (fun i _ => by simpa [Finset.sum_filter] using W.action_mass i (accept i))

end ActionWeights
end DesignThresholds.Bulk
