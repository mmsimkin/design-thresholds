module

public import DesignThresholds.DamageRate

@[expose] public section

/-! Split historical damage charges by root type while retaining the original
times of all selected tests and the terminal state of the original prefix. -/
noncomputable section
namespace DesignThresholds.Damage

namespace TypeSlice
variable {R : Type*} (history : List R) (times : Finset (Fin history.length))

/-- Read the selected original times in chronological order. -/
def ridges := List.ofFn fun i => history.get (times.orderEmbOfFin rfl i)

def originalTime (i : Fin (ridges history times).length) : Fin history.length :=
  (times.orderEmbOfFin rfl) (Fin.cast List.length_ofFn i)

theorem originalTime_mem (i : Fin (ridges history times).length) : originalTime history times i ∈ times :=
  times.orderEmbOfFin_mem rfl _

theorem originalTime_strict : StrictMono (originalTime history times) :=
  fun _ _ h => (times.orderEmbOfFin rfl).strictMono h

theorem ridge_at (i : Fin (ridges history times).length) :
    (ridges history times).get i = history.get (originalTime history times i) :=
  List.get_ofFn _ _

/-- Reindex pre-deletion states along the slice. At its end use the terminal
state of the original prefix, including records from unselected times. -/
def clock : ℕ →o ℕ where
  toFun j := if h : j < times.card then (times.orderEmbOfFin rfl ⟨j,h⟩).val else history.length
  monotone' := by
    intro i j hij
    dsimp only
    split_ifs with hi hj hj
    · exact (times.orderEmbOfFin rfl).monotone (show (⟨i,hi⟩ : Fin times.card) ≤ ⟨j,hj⟩ from hij)
    · exact (times.orderEmbOfFin rfl ⟨i,hi⟩).isLt.le
    · omega
    · rfl

theorem clock_at (j : Fin (ridges history times).length) :
    clock history times j.val = (originalTime history times j).val := by
  have h : j.val < times.card := by simpa only [ridges,List.length_ofFn] using j.isLt
  simp only [clock,OrderHom.coe_mk,dite_eq_left h]
  rfl

theorem clock_terminal : clock history times (ridges history times).length = history.length := by
  simp [ridges,clock]

theorem mem_ridges {z : R} : z ∈ ridges history times ↔ ∃ j ∈ times, history.get j = z := by
  rw [ridges,List.mem_ofFn]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨_,times.orderEmbOfFin_mem rfl i,h⟩
  · rintro ⟨j,hj,h⟩
    have hm : j ∈ Set.range (times.orderEmbOfFin rfl) := by simpa using hj
    obtain ⟨i,rfl⟩ := hm
    exact ⟨i,h⟩

end TypeSlice

variable {R E I : Type*} [DecidableEq R] [DecidableEq I]

/-- Choose one occurrence of every distinct ridge, and a frequent root type
at that occurrence. The chronological sublists partition the distinct physical
ridges exactly, even for an input list with repeated ridge names. -/
theorem partition_damage_history (history : List R) (badAt : Fin history.length → Finset E)
    (kind : E → I) (types : Finset I) (populated : types.Nonempty)
    (valid : ∀ j, ∀ e ∈ badAt j, kind e ∈ types) {η n : ℝ}
    (many : ∀ j, η*n ≤ ((badAt j).card:ℝ)) :
    ∃ (chosen : R → I) (times : I → Finset (Fin history.length)),
      (∀ z ∈ history, chosen z ∈ types) ∧
      (∀ t, (TypeSlice.ridges history (times t)).toFinset = history.toFinset.filter (chosen · = t)) ∧
      (∀ t j, j ∈ times t → chosen (history.get j) = t ∧
        (η/(types.card:ℝ))*n ≤ (((badAt j).filter (kind · = t)).card:ℝ)) := by
  classical
  let pick (z : R) (hz : z ∈ history) := (List.mem_iff_get.mp hz).choose
  have pickEq {x y : R} (hx : x ∈ history) (hy : y ∈ history) (e : x = y) : pick x hx = pick y hy := by
    subst y
    rfl
  have selected (z : R) (hz : z ∈ history) : history.get (pick z hz) = z :=
    (List.mem_iff_get.mp hz).choose_spec
  choose fav inTypes plentiful using fun j => frequent_root_type (badAt j) types kind (valid j) populated
  let chosen (z : R) := if h : z ∈ history then fav (pick z h) else populated.choose
  let times (t : I) := Finset.univ.filter fun j : Fin history.length =>
    j = pick (history.get j) (history.get_mem j) ∧ fav j = t
  refine ⟨chosen,times,?_,?_,?_⟩
  · intro z hz
    simpa [chosen,hz] using inTypes (pick z hz)
  · intro t
    ext z
    simp only [List.mem_toFinset,Finset.mem_filter,TypeSlice.mem_ridges]
    constructor
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨hj',hf⟩ := (Finset.mem_filter.mp hj).2
      exact ⟨history.get_mem j,by simpa only [chosen,dite_eq_left (history.get_mem j),← hj'] using hf⟩
    · rintro ⟨hz,ht⟩
      let j := pick z hz
      have e : history.get j = z := selected z hz
      refine ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩,e⟩
      · exact pickEq hz (history.get_mem j) e.symm
      · simpa [chosen,hz,j] using ht
  · intro t j hj
    obtain ⟨hj',hf⟩ := (Finset.mem_filter.mp hj).2
    refine ⟨by simpa only [chosen,dite_eq_left (history.get_mem j),← hj'] using hf,?_⟩
    have ht : 0 < (types.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr populated)
    rw [div_mul_eq_mul_div,div_le_iff₀ ht,← hf,mul_comm _ (types.card:ℝ)]
    exact le_trans (many j) (by exact_mod_cast plentiful j)

/-- Restrict the bad root set at the original pre-deletion state to the
one physical type used in this slice. -/
def TypeSlice.roots (history : List R) (times : Finset (Fin history.length))
    (badAt : Fin history.length → Finset E) (kind : E → I) (t : I)
    (j : Fin (TypeSlice.ridges history times).length) :=
  (badAt (TypeSlice.originalTime history times j)).filter (kind · = t)

/-- A uniform bound on each chronological single-type slice bounds the total
number of distinct historical ridges by the number of possible types times
that bound. The original sample and the state functions are common to all slices. -/
theorem all_type_damage_bound {V : Type*} [DecidableEq V]
    (history : List (Finset V)) (badAt : Fin history.length → Finset E)
    (kind : E → I) (types : Finset I) (populated : types.Nonempty)
    (valid : ∀ j, ∀ e ∈ badAt j, kind e ∈ types) {η n bound : ℝ}
    (many : ∀ j, η*n ≤ ((badAt j).card:ℝ))
    (oneType : ∀ t ∈ types, ∀ times : Finset (Fin history.length),
      (∀ j, (η/(types.card:ℝ))*n ≤ ((TypeSlice.roots history times badAt kind t j).card:ℝ)) →
      ((TypeSlice.ridges history times).toFinset.card:ℝ) ≤ bound) :
    (history.toFinset.card:ℝ) ≤ types.card*bound := by
  obtain ⟨chosen,times,validType,partition,frequent⟩ :=
    partition_damage_history history badAt kind types populated valid many
  apply sum_ridge_types history.toFinset types chosen (fun z hz => validType z (List.mem_toFinset.mp hz))
  intro t ht
  rw [← partition t]
  apply oneType t ht
  intro j
  exact (frequent t _ (TypeSlice.originalTime_mem history (times t) j)).2

/-- Sum the finite charge itself without dividing by its coefficient. Consequently
the identity of the sampled density on the two sides is preserved before any
numeric choice of the density or the error tolerance. -/
theorem all_type_damage_charge (history : List R) (badAt : Fin history.length → Finset E)
    (kind : E → I) (types : Finset I) (populated : types.Nonempty)
    (valid : ∀ j, ∀ e ∈ badAt j, kind e ∈ types) {η n coefficient error : ℝ}
    (many : ∀ j, η*n ≤ ((badAt j).card:ℝ))
    (oneType : ∀ t ∈ types, ∀ times : Finset (Fin history.length),
      (∀ j, (η/(types.card:ℝ))*n ≤ ((TypeSlice.roots history times badAt kind t j).card:ℝ)) →
      coefficient*((TypeSlice.ridges history times).toFinset.card:ℝ) ≤ error) :
    coefficient*(history.toFinset.card:ℝ) ≤ types.card*error := by
  obtain ⟨chosen,times,validType,partition,frequent⟩ :=
    partition_damage_history history badAt kind types populated valid many
  have charge (t : I) (ht : t ∈ types) :
      coefficient*((history.toFinset.filter (chosen · = t)).card:ℝ) ≤ error := by
    rw [← partition t]
    exact oneType t ht (times t) fun j => (frequent t _ (TypeSlice.originalTime_mem history (times t) j)).2
  have count := Finset.sum_card_fiberwise_eq_card_filter history.toFinset types chosen
  rw [Finset.filter_eq_self.mpr (fun z hz => validType z (List.mem_toFinset.mp hz))] at count
  rw [← count,Nat.cast_sum,Finset.mul_sum]
  exact (Finset.sum_le_sum charge).trans_eq (by simp [nsmul_eq_mul])

end DesignThresholds.Damage
