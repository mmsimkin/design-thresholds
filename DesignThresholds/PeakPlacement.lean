module

public import DesignThresholds.CornerCounts

@[expose] public section

/-! Choose all nondistinguished corners before the target is known.
At each capacity unit the sum of earlier loads over all masks has bounded
average on the allowable replacement tuples. A single choice therefore
keeps every mask load bounded independently of the part size. -/
noncomputable section
namespace DesignThresholds.PartiteBox.Peaks
open Finset
open scoped Classical
variable {ι V K : Type*} [Fintype ι] [Fintype V]
local notation "m" => Fintype.card V
local notation "d" => Fintype.card ι

def load (placed : Finset K) (cell alt : K→ι→V) (S : Finset ι) (w : ι→V) :=
  (placed.filter (fun t => corner S (cell t) (alt t)=w)).card

omit [Fintype V] in
private theorem matches_corner (S : Finset ι) (v a u b : ι→V) :
    corner S u b=corner S v a ↔ agrees S a b ∧ agrees Sᶜ u v := by
  constructor
  · intro eq
    exact ⟨fun i hi => by simpa [corner,hi] using (congrFun eq i).symm,
      fun i hi => by simpa [corner,mem_compl.mp hi] using congrFun eq i⟩
  · rintro ⟨h,k⟩
    funext i
    by_cases hi : i∈S
    · simpa [corner,hi] using (h i hi).symm
    · simpa [corner,hi] using k i (mem_compl.mpr hi)

theorem total_load (placed : Finset K) (cell alt : K→ι→V) (S : Finset ι) (v : ι→V) :
    ∑ a∈avoid v,load placed cell alt S (corner S v a)≤
      (placed.filter (fun t => agrees Sᶜ (cell t) v)).card*(m-1)^(d-S.card) := by
  simp only [load,card_filter]
  rw [sum_comm,sum_mul]
  apply sum_le_sum
  intro t _
  by_cases same : agrees Sᶜ (cell t) v
  · simp only [matches_corner,same,and_true,ite_eq_left,one_mul]
    simpa only [card_filter] using hit_count S v (alt t)
  · simp [matches_corner,same]

/-- A cap uniform in the original cell and in all previous choices. -/
theorem choose_alternative (placed : Finset K) (cell alt : K→ι→V) (v : ι→V) (B : ℕ) (size : 2≤m)
    (line : ∀ (i : ι) (u : ι→V),(placed.filter (fun t => agrees ({i}ᶜ) (cell t) u)).card≤B*m) :
    ∃ a∈avoid v,∀ S : Finset ι,S.Nonempty → load placed cell alt S (corner S v a)≤4^d*B := by
  let masks := (univ : Finset (Finset ι)).erase ∅
  let cost (a : ι→V) := ∑ S∈masks,load placed cell alt S (corner S v a)
  have nle : m≤2*(m-1) := by omega
  have single (S : Finset ι) (hS : S∈masks) : ∑ a∈avoid v,load placed cell alt S (corner S v a)≤
      (avoid v).card*(2^d*B) := by
    have active := nonempty_iff_ne_empty.mpr (mem_erase.mp hS).1
    have bound := (total_load placed cell alt S v).trans (Nat.mul_le_mul_right _
      (token_fiber placed cell B line S active v))
    apply bound.trans
    have s := S.card_le_univ
    have growth := Nat.pow_le_pow_left nle S.card
    rw [mul_pow] at growth
    have exp : S.card+(d-S.card)=d := by omega
    calc
      B*m^S.card*(m-1)^(d-S.card) ≤ B*(2^S.card*(m-1)^S.card)*(m-1)^(d-S.card) := by gcongr
      _ = ((m-1)^S.card*(m-1)^(d-S.card))*(2^S.card*B) := by ring
      _ = (m-1)^d*(2^S.card*B) := by rw [←pow_add,exp]
      _ ≤ (avoid v).card*(2^d*B) := by rw [avoid_size];gcongr
  have masks_card : masks.card≤2^d := by
    calc masks.card ≤ Fintype.card (Finset ι) := masks.card_le_univ
         _ = _ := Fintype.card_finset
  have total : ∑ a∈avoid v,cost a≤(avoid v).card*(4^d*B) := by
    dsimp only [cost];rw [sum_comm]
    apply (sum_le_sum single).trans
    rw [sum_const,nsmul_eq_mul]
    calc
      _ ≤ 2^d*((avoid v).card*(2^d*B)) := Nat.mul_le_mul_right _ masks_card
      _ = _ := by rw [show (4:ℕ)^d=2^d*2^d by rw [←mul_pow];rfl];ring
  have available : (avoid v).Nonempty := card_pos.mp (by rw [avoid_size];exact pow_pos (by omega) _)
  obtain ⟨a,ha,hcost⟩ := exists_le_of_sum_le (f:=cost) (g:=fun _ => 4^d*B) available (by simpa using total)
  refine ⟨a,ha,fun S nonempty => ?_⟩
  exact (single_le_sum (f:=fun T => load placed cell alt T (corner T v a)) (fun _ _ => Nat.zero_le _)
    (mem_erase.mpr ⟨nonempty.ne_empty,mem_univ _⟩)).trans hcost

theorem common_alternatives (tokens : Finset K) (cell : K→ι→V) (B : ℕ) (size : 2≤m)
    (line : ∀ (i : ι) (u : ι→V),(tokens.filter (fun t => agrees ({i}ᶜ) (cell t) u)).card≤B*m) :
    ∃ alt : K→ι→V,(∀ t∈tokens,alt t∈avoid (cell t)) ∧
      ∀ S : Finset ι,S.Nonempty → ∀ w,load tokens cell alt S w≤4^d*B+1 := by
  induction tokens using Finset.induction_on with
  | empty => exact ⟨cell,by simp,fun _ _ _ => by simp [load]⟩
  | @insert t T fresh ih =>
    have small (i : ι) (u : ι→V) : (T.filter (fun t => agrees ({i}ᶜ) (cell t) u)).card≤B*m :=
      (card_le_card (filter_subset_filter _ (subset_insert t T))).trans (line i u)
    obtain ⟨alt,allowed,cap⟩ := ih small
    obtain ⟨a,ha,low⟩ := choose_alternative T cell alt (cell t) B size small
    let next := Function.update alt t a
    have keep (j : K) (hj : j∈T) : next j=alt j := Function.update_of_ne (show j≠t from fun eq => fresh (eq ▸ hj)) ..
    refine ⟨next,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simpa [next] using ha
      · rw [keep j hj];exact allowed j hj
    · intro S active w
      have retained : (T.filter (fun j => corner S (cell j) (next j)=w))=
          T.filter (fun j => corner S (cell j) (alt j)=w) := filter_congr (fun j hj => by rw [keep j hj])
      by_cases hit : corner S (cell t) a=w
      · have outside : t∉T.filter (fun j => corner S (cell j) (alt j)=w) := fun ht => fresh (mem_filter.mp ht).1
        have good := low S active
        rw [hit] at good
        simpa [load,filter_insert,next,hit,←show Function.update alt t a=next from rfl,retained,
          card_insert_of_notMem outside] using Nat.succ_le_succ good
      · simpa [load,filter_insert,next,hit,←show Function.update alt t a=next from rfl,retained] using cap S active w

end DesignThresholds.PartiteBox.Peaks
