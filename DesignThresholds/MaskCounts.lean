module

public import DesignThresholds.CommonMask
public import DesignThresholds.PivotSample
public import DesignThresholds.ReserveCounts

@[expose] public section

/-! Marginal probabilities, rainbow degree tests, and coloured placement
counts on one common physical mask. -/
noncomputable section
open scoped Classical
namespace DesignThresholds.Mask
open Bulk.Product Finset
variable {E A C : Type*} [Fintype E] [DecidableEq E] [Fintype C] [DecidableEq C]
variable {μ ρ : ℝ} (μn : 0≤μ) (ρn : 0≤ρ) (room : μ+ρ≤1) (inh : 0<Fintype.card C)

theorem reserve_on_faces {V : Type*} [DecidableEq V] (Q : Finset V) (event : Finset V→Prop) :
    prob (law Q C μ ρ μn ρn room inh)
        (fun x => event ((reserve x).map (Function.Embedding.subtype (·∈Q)))) = Bernoulli.prob Q ρ event := by
  let j := Function.Embedding.subtype (fun i => i ∈ Q)
  rw [reserve_events μn ρn room inh (fun h => event (h.map j)),←Bernoulli.prob_map]
  congr 1
  exact Q.attach_map_val

/-- Rainbow on precisely the specified palette. The coordinate of the
root face need not be exposed as part of this test. -/
def rainbow (edges : Finset E) (palette : Finset C) (x : E→Outcome C) :=
  ∃ f : ↥edges ≃ ↥palette, ∀ i : ↥edges, x i=some (some (f i).val)

theorem rainbow_probability (edges : Finset E) (palette : Finset C) (sized : edges.card=palette.card) :
    prob (law E C μ ρ μn ρn room inh) (rainbow edges palette) =
      edges.card.factorial*(μ/Fintype.card C)^edges.card := by
  classical
  let L := law E C μ ρ μn ρn room inh
  let ok (e : ↥edges ≃ ↥palette) (x : E→Outcome C) := ∀ i : ↥edges, x i=some (some (e i).val)
  have mass (e : ↥edges ≃ ↥palette) : prob L (ok e) = (μ/Fintype.card C)^edges.card := by
    let f (i : E) : C := if hi : i∈edges then (e ⟨i,hi⟩).val else
      Classical.choice (Fintype.card_pos_iff.mp inh)
    have eq : ok e = (fun x => (∀ i∈edges,x i=some (some (f i))) ∧ ∀ i∈(∅:Finset E), x i=some none) := by
      funext x
      apply propext
      simp only [forall_mem_empty_iff,and_true]
      exact ⟨fun h i hi => by simpa only [f,dite_eq_left hi] using h ⟨i,hi⟩,
        fun h i => by simpa only [f,dite_eq_left i.property] using h i i.property⟩
    rw [eq]
    simpa only [card_empty,pow_zero,mul_one] using prescribed μn ρn room inh edges ∅ f (disjoint_empty_right _)
  have unique (x) (a b : ↥edges ≃ ↥palette) (pa : ok a x) (pb : ok b x) : a=b := by
    ext i
    exact Option.some.inj (Option.some.inj ((pa i).symm.trans (pb i)))
  have total (x : E→Outcome C) : (if rainbow edges palette x then (1:ℝ) else 0) =
      ∑ f : ↥edges ≃ ↥palette, if ok f x then 1 else 0 := by
    by_cases h : rainbow edges palette x
    · obtain ⟨e,yes⟩ := h
      rw [sum_eq_single e,ite_eq_left ⟨e,yes⟩,ite_eq_left yes]
      · intro b _ ne
        exact ite_eq_right (fun hb => ne (unique x b e hb yes))
      · simp
    · rw [ite_eq_right h]
      exact (sum_eq_zero (fun e _ => ite_eq_right (fun he => h ⟨e,he⟩))).symm
  rw [prob_indicator]
  simp_rw [total]
  unfold expectation
  simp_rw [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ e : ↥edges ≃ ↥palette, prob L (ok e) := sum_congr rfl (fun e _ => (prob_indicator ..).symm)
    _ = _ := by simp only [mass,sum_const,card_univ,nsmul_eq_mul,Fintype.card_equiv (equivOfCardEq sized),Fintype.card_coe]

def tested (objs : Finset A) (pass : A→(E→Outcome C)→Prop) (x : E→Outcome C) :=
  objs.filter (fun a => pass a x)

omit [DecidableEq C] in
theorem tested_mean (L : Law (fun _ : E=>Outcome C)) (objs : Finset A) (pass : A→(E→Outcome C)→Prop) :
    expectation L (fun x => ((tested objs pass x).card:ℝ)) = ∑ a∈objs, prob L (pass a) := by
  classical
  have cnt (x) : ((tested objs pass x).card:ℝ) = ∑ a∈objs, if pass a x then 1 else 0 := by
    simp [tested]
  unfold expectation
  simp_rw [cnt,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun a _ => (prob_indicator ..).symm)

omit [Fintype E] [Fintype C] [DecidableEq C] in
private theorem tested_change (objs : Finset A) (pass : A→(E→Outcome C)→Prop) (need : A→Finset E)
    (sees : ∀ a∈objs, ∀ x y, (∀ i∈need a,x i=y i) → (pass a x ↔ pass a y))
    (i : E) (x : E→Outcome C) (v : Outcome C) :
    |((tested objs pass (Function.update x i v)).card:ℝ)-(tested objs pass x).card| ≤ (objs.filter (fun a => i∈need a)).card := by
  classical
  let y := Function.update x i v
  let val (z : E→Outcome C) (a : A) : ℝ := if pass a z then 1 else 0
  have cnt (z : E→Outcome C) : ((tested objs pass z).card:ℝ)=∑ a∈objs,val z a := by simp [tested,val]
  rw [cnt,cnt,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ a∈objs, if i∈need a then (1:ℝ) else 0 := sum_le_sum (fun a ha => by
      by_cases use : i∈need a
      · by_cases h : pass a y <;> by_cases k : pass a x <;> simp only [show Function.update x i v=y from rfl,val,ite_eq_left use,h,k] <;> norm_num
      · have eq := sees a ha y x (fun j hj => Function.update_of_ne (show j≠i from fun he => use (he ▸ hj)) v x)
        simp only [show Function.update x i v=y from rfl,val,eq,sub_self,abs_zero,ite_eq_right use,le_refl])
    _ = _ := by simp

omit [DecidableEq C] in
/-- For a family of tests each of which sees a bounded set of physical
faces, count all passing objects. The variance bound uses the maximum load
times the total number of incidences, and applies to rainbow or ordered tests. -/
theorem tested_tail (L : Law (fun _ : E=>Outcome C)) (objs : Finset A) (pass : A→(E→Outcome C)→Prop)
    (need : A→Finset E) (sees : ∀ a∈objs, ∀ x y, (∀ i∈need a,x i=y i) → (pass a x ↔ pass a y))
    (width : ℕ) (size : ∀ a∈objs, (need a).card≤width) (cap : ℝ)
    (load : ∀ i, ((objs.filter (fun a => i∈need a)).card:ℝ)≤cap) (nc : 0≤cap)
    {t : ℝ} (ht : 0≤t) (small : t*cap≤1) (z : ℝ) :
    prob L (fun x => z ≤ |((tested objs pass x).card:ℝ)-∑ a∈objs,prob L (pass a)|) ≤
      2*Real.exp (t^2*cap*(objs.card*width)-t*z) := by
  let c (i : E) : ℝ := (objs.filter (fun a => i∈need a)).card
  rw [←tested_mean]
  apply (categorical_tail L ht c _ z (tested_change objs pass need sees)
    (fun i => (mul_le_mul_of_nonneg_left (load i) ht).trans small)).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr (sub_le_sub_right _ _)
  have all : ∑ i,c i ≤ (objs.card:ℝ)*width := by
    dsimp [c]
    exact_mod_cast Pattern.sum_load (univ:Finset E) objs need size
  calc
    _ ≤ ∑ i,(t^2*cap)*c i := sum_le_sum (fun i _ => by
      have h : c i≤cap := load i
      have nonneg : 0≤c i := Nat.cast_nonneg _
      nlinarith only [mul_le_mul_of_nonneg_right h (mul_nonneg (sq_nonneg t) nonneg)])
    _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left all (mul_nonneg (sq_nonneg t) nc)

end DesignThresholds.Mask
