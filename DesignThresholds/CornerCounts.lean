module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic

@[expose] public section

/-! Counting candidate corners of full difference boxes on a product of
finite parts. All counts concern individual capacity units, including
distinct units supported on the same original cell. -/
noncomputable section
namespace DesignThresholds.PartiteBox.Peaks
open Finset
open scoped Classical
variable {ι V K : Type*} [Fintype ι] [Fintype V]
local notation "m" => Fintype.card V

def agrees (S : Finset ι) (u v : ι→V) := ∀ i∈S,u i=v i

def corner (S : Finset ι) (original alt : ι→V) (i : ι) := if i∈S then alt i else original i

def avoid (v : ι→V) := Fintype.piFinset (fun i => univ.erase (v i))

theorem avoid_size (v : ι→V) : (avoid v).card=(m-1)^Fintype.card ι := by
  simp [avoid,Fintype.card_piFinset,card_erase_of_mem]

theorem fiber_size (S : Finset ι) (u : ι→V) :
    (univ.filter (fun v => agrees S v u)).card=m^(Fintype.card ι-S.card) := by
  have eq : univ.filter (fun v => agrees S v u)=Fintype.piFinset (fun i => if i∈S then {u i} else univ) := by
    apply Finset.ext
    intro v
    rw [Finset.mem_filter, Fintype.mem_piFinset, and_iff_right (mem_univ v)]
    unfold agrees
    constructor
    · intro same i
      by_cases hi : i∈S <;> simp [hi,same]
    · intro h i hi
      simpa [hi] using h i
  rw [eq,Fintype.card_piFinset]
  simp [apply_ite Finset.card,prod_ite,filter_notMem_eq_sdiff,←compl_eq_univ_sdiff,card_compl]

theorem hit_count (S : Finset ι) (v w : ι→V) :
    ((avoid v).filter (fun alt => agrees S alt w)).card≤(m-1)^(Fintype.card ι-S.card) := by
  let choices (i : ι) := if i∈S then {w i} else univ.erase (v i)
  have sub : (avoid v).filter (fun alt => agrees S alt w)⊆Fintype.piFinset choices := by
    intro alt h
    obtain ⟨allowed,same⟩ := mem_filter.mp h
    exact Fintype.mem_piFinset.mpr (fun i => by
      by_cases hi : i∈S
      · simp [choices,hi,same i hi]
      · simpa [choices,hi] using Fintype.mem_piFinset.mp allowed i)
  apply (card_le_card sub).trans_eq
  rw [Fintype.card_piFinset]
  simp [choices,apply_ite Finset.card,card_erase_of_mem,prod_ite,filter_notMem_eq_sdiff,←compl_eq_univ_sdiff,card_compl]

/-- A uniform line bound controls every fiber obtained by freeing one or
more coordinates. -/
theorem token_fiber (tokens : Finset K) (cell : K→ι→V) (B : ℕ)
    (line : ∀ (i : ι) (v : ι→V),(tokens.filter (fun t => agrees ({i}ᶜ) (cell t) v)).card≤B*m)
    (S : Finset ι) (nonempty : S.Nonempty) (v : ι→V) :
    (tokens.filter (fun t => agrees Sᶜ (cell t) v)).card≤B*m^S.card := by
  obtain ⟨i,hi⟩ := nonempty
  let F := tokens.filter (fun t => agrees Sᶜ (cell t) v)
  let reps := univ.filter (fun w => agrees (insert i Sᶜ) w v)
  let key (t : K) := Function.update (cell t) i (v i)
  have key_mem {t : K} (ht : t∈F) : key t∈reps := by
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · simp [key]
    · have ne : j≠i := fun eq => (mem_compl.mp hj) (eq ▸ hi)
      simpa [key,Function.update_of_ne ne] using (mem_filter.mp ht).2 j hj
  have cover : F⊆reps.biUnion (fun w => tokens.filter (fun t => agrees ({i}ᶜ) (cell t) w)) := by
    intro t ht
    refine mem_biUnion.mpr ⟨key t,key_mem ht,mem_filter.mpr ⟨(mem_filter.mp ht).1,?_⟩⟩
    intro j hj
    have ne : j≠i := by simpa using hj
    simp [key,Function.update_of_ne ne]
  have count := (card_le_card cover).trans (card_biUnion_le_card_mul reps _ (B*m) (fun w _ => line i w))
  have pos := (Finset.card_pos.mpr ⟨i,hi⟩ : 0<S.card)
  have si := S.card_le_univ
  have ic : i∉Sᶜ := by simpa using hi
  have step : Fintype.card ι-(insert i Sᶜ).card+1=S.card := by rw [card_insert_of_notMem ic,card_compl];omega
  calc
    F.card ≤ reps.card * (B*m) := count
    _ = B*m^(Fintype.card ι-(insert i Sᶜ).card+1) := by rw [pow_succ];dsimp [reps];rw [fiber_size];ring
    _ = B*m^S.card := by rw [step]

end DesignThresholds.PartiteBox.Peaks
