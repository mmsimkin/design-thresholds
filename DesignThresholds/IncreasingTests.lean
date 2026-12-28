module

public import DesignThresholds.Expectation
public import Mathlib.Combinatorics.SetFamily.FourFunctions

@[expose] public section

/-! Positive correlation for the free Bernoulli law on the still-unrevealed
physical blocks. The tests may depend on the fixed bits of the history. -/
noncomputable section
namespace DesignThresholds.Process.Arrival
open Finset Bernoulli
open scoped Classical
variable {E : Type} [DecidableEq E] [Fintype E]

omit [Fintype E] in
private theorem modular_weight {A B Q : Finset E} (a : A⊆Q) (b : B⊆Q) (p : ℝ) :
    weight Q A p*weight Q B p=weight Q (A∩B) p*weight Q (A∪B) p := by
  have c := card_union_add_card_inter A B
  have h : (Q\A).card+(Q\B).card=(Q\(A∩B)).card+(Q\(A∪B)).card := by
    rw [card_sdiff_of_subset a,card_sdiff_of_subset b,card_sdiff_of_subset (inter_subset_left.trans a),
      card_sdiff_of_subset (union_subset a b)]
    have := card_le_card a;have := card_le_card b;have := card_le_card (union_subset a b)
    have := card_le_card (inter_subset_left.trans a : A∩B⊆Q)
    omega
  simp only [weight,mul_mul_mul_comm (p^A.card),←pow_add]
  rw [h,show A.card+B.card=(A∩B).card+(A∪B).card by omega,pow_add,pow_add]
  ring

def Increasing (T : Finset E→Prop) : Prop := ∀ ⦃A B⦄,A⊆B → T A → T B

theorem increasing_correlation (Q : Finset E) {p : ℝ} (hp : 0≤p) (pu : p≤1)
    (A B : Finset E→Prop) (a : Increasing A) (b : Increasing B) :
    prob Q p A*prob Q p B≤prob Q p (fun H=>A H ∧ B H) := by
  let μ (H : Finset E) := if H⊆Q then weight Q H p else 0
  let ind (T : Finset E→Prop) (H : Finset E) : ℝ := if T H then 1 else 0
  have pos : 0≤μ := fun H=>by dsimp only [μ];split_ifs <;> first | exact le_rfl | exact weight_nonneg hp pu
  have ip (T : Finset E→Prop) : 0≤ind T := fun H=>by dsimp only [ind];split_ifs <;> norm_num
  have mono (T : Finset E→Prop) (t : Increasing T) : Monotone (ind T) := by
    intro X Y sub;by_cases old : T X
    · simp [ind,old,t sub old]
    · simpa [ind,old] using ip T Y
  have ident (T : Finset E→Prop) : (∑ H,μ H*ind T H)=prob Q p T := by
    unfold prob
    rw [sum_filter]
    apply (sum_subset (subset_univ Q.powerset) (fun H _ out=>by
      simp [μ,show ¬H⊆Q from fun h=>out (mem_powerset.mpr h)])).symm.trans
    apply sum_congr rfl;intro H hH;by_cases yes : T H <;> simp [μ,ind,mem_powerset.mp hH,yes]
  have mass : (∑H,μ H)=1 := by simpa [ind,prob_true] using ident (fun _=>True)
  have mult (X Y : Finset E) : μ X * μ Y≤μ (X⊓Y)*μ (X⊔Y) := by
    change _≤μ (X∩Y)*μ (X∪Y)
    by_cases x : X⊆Q
    · by_cases y : Y⊆Q
      · simpa only [μ,ite_eq_left x,ite_eq_left y,ite_eq_left (inter_subset_left.trans x),ite_eq_left (union_subset x y)] using (modular_weight x y p).le
      · simpa [μ,y] using mul_nonneg (pos (X∩Y)) (pos (X∪Y))
    · simpa [μ,x] using mul_nonneg (pos (X∩Y)) (pos (X∪Y))
  have both (H : Finset E) : ind A H*ind B H=ind (fun H=>A H ∧ B H) H := by
    by_cases x : A H <;> by_cases y : B H <;> simp [ind,x,y]
  simpa only [ident,mass,one_mul,both] using fkg (ind A) (ind B) μ pos (ip A) (ip B) (mono _ a) (mono _ b) mult

end DesignThresholds.Process.Arrival
