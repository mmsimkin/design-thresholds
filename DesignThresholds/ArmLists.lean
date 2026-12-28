module

public import DesignThresholds.AdaptiveBundles
public import DesignThresholds.PatternLoads

@[expose] public section

/-! Physical arm lists for one switch installation in §6. Each bit carries
the root-face index as well as the extending block. -/
noncomputable section
open Classical
namespace DesignThresholds.ArmLists
open Bernoulli
variable {P V I E X : Type*} [DecidableEq I] [DecidableEq V] [DecidableEq E]

/-- An outcome with exactly d prescribed retained bits has mass bounded
uniformly below at scale N⁻ᵈ, when the experiment contains at most dN bits. -/
theorem prescribed_mass (Q H : Finset E) {N : ℝ} {d : ℕ}
    (large : 2 ≤ N) (cap : (Q.card:ℝ) ≤ d*N) (width : H.card = d) :
    Real.exp (-2*d) / N^d ≤ weight Q H N⁻¹ := by
  have np : 0 < N := by linarith
  have p : 0 < N⁻¹ := inv_pos.mpr np
  have small : N⁻¹ ≤ 1/2 := by rw [inv_eq_one_div,div_le_div_iff₀ np (by norm_num)]; linarith
  have pos : 0 < 1-N⁻¹ := by linarith
  have lower : -(2*N⁻¹) ≤ Real.log (1-N⁻¹) := by
    apply le_trans _ (Real.one_sub_inv_le_log_of_pos pos)
    rw [le_sub_comm]
    apply (inv_le_iff_one_le_mul₀ pos).mpr
    nlinarith only [mul_nonneg p.le (show 0 ≤ 1-2*N⁻¹ by linarith)]
  have hc : (((Q \ H).card):ℝ) ≤ d*N :=
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.sdiff_subset))).trans cap
  have floor : Real.exp (-2*d) ≤ (1-N⁻¹)^(Q \ H).card := by
    rw [← Real.exp_log pos,← Real.exp_natCast_mul,Real.exp_le_exp]
    calc
      _ = (d*N)*(-(2*N⁻¹)) := by field_simp
      _ ≤ (((Q \ H).card):ℝ)*(-(2*N⁻¹)) :=
        mul_le_mul_of_nonpos_right hc (by linarith)
      _ ≤ _ := mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg _)
  simpa [weight,width,div_eq_mul_inv,mul_comm] using mul_le_mul_of_nonneg_left floor (pow_nonneg p.le d)

/-- Sum the disjoint outcomes on which each list is precisely the requested
singleton. The conditional success statistic may use additional randomness.
A fiber of placements with the same physical arms is counted once. -/
theorem success_mass (Q : Finset E) (A : Finset X) (arms : X → Finset E)
    (success : Finset E → ℝ) {N C : ℝ} {d : ℕ}
    (large : 2 ≤ N) (cap : (Q.card:ℝ) ≤ d*N) (cp : 0 < C)
    (inside : ∀ x ∈ A, arms x ⊆ Q) (width : ∀ x ∈ A, (arms x).card = d)
    (non : ∀ H ⊆ Q, 0 ≤ success H)
    (single : ∀ H ∈ A.image arms, ((A.filter (arms · = H)).card:ℝ)/C ≤ success H) :
    A.card*(Real.exp (-2*d)/N^d)/C ≤ expect Q N⁻¹ success := by
  have np : 0 < N := by linarith
  have ph : N⁻¹ ≤ 1 := (inv_le_one₀ np).mpr (by linarith)
  let mass := Real.exp (-2*d)/N^d
  have sub : A.image arms ⊆ Q.powerset := by
    rintro H hH
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hH
    exact Finset.mem_powerset.mpr (inside a ha)
  have fibers := Finset.sum_card_fiberwise_eq_card_filter A (A.image arms) arms
  rw [Finset.filter_true_of_mem (fun a ha => Finset.mem_image_of_mem arms ha)] at fibers
  have total : ∑ H ∈ A.image arms, ((A.filter (arms · = H)).card:ℝ) = A.card := by exact_mod_cast fibers
  calc
    _ = ∑ H ∈ A.image arms, mass*((A.filter (arms · = H)).card/C) := by
      simp only [div_eq_mul_inv,← Finset.mul_sum,← Finset.sum_mul,total]; dsimp [mass]; ring
    _ ≤ ∑ H ∈ A.image arms, weight Q H N⁻¹ * success H := by
      apply Finset.sum_le_sum
      intro H hH
      obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp hH
      apply mul_le_mul (prescribed_mass Q H large cap (eq ▸ width x hx)) (single H hH)
        (div_nonneg (Nat.cast_nonneg _) cp.le) (weight_nonneg (inv_nonneg.mpr np.le) ph)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub (fun H hH _ =>
      mul_nonneg (weight_nonneg (inv_nonneg.mpr np.le) ph) (non H (Finset.mem_powerset.mp hH)))

/-- Physical block incidences required by a placement. -/
def arms (roots : Finset I) (fixed : I → Finset V) (slots : I → Finset P) (f : P → V) :
    Finset (I × Finset V) :=
  roots.image (fun i => (i,fixed i ∪ (slots i).image f))

theorem card_arms (roots : Finset I) (fixed : I → Finset V) (slots : I → Finset P) (f : P → V) :
    (arms roots fixed slots f).card = roots.card :=
  Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)

variable [Fintype P] [DecidableEq P]

/-- The common-arm fiber bound works with different alphabets of size n,
including the individual part classes of the partite case. -/
theorem fiber_bound (roots : Finset I) (fixed : I → Finset V) (slots : I → Finset P)
    (alphabet : P → Finset V) (A : Finset (P → V)) {q s n : ℕ}
    (domains : ∀ i, (alphabet i).card ≤ n) (sub : A ⊆ Fintype.piFinset alphabet)
    (dis : (roots : Set I).PairwiseDisjoint slots) (width : ∀ i ∈ roots, (slots i).card = s)
    (blocks : ∀ f ∈ A, ∀ i ∈ roots, (fixed i ∪ (slots i).image f).card ≤ q)
    (H : Finset (I × Finset V)) (hH : H ∈ A.image (arms roots fixed slots)) :
    (A.filter (arms roots fixed slots · = H)).card ≤
      (roots.card*q)^(roots.card*s)*n^(Fintype.card P-roots.card*s) := by
  obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp hH
  let U := roots.biUnion slots
  let V₀ := H.biUnion Prod.snd
  have uc : U.card = roots.card*s := by
    rw [Finset.card_biUnion dis,Finset.sum_const_nat width]
  have vc : V₀.card ≤ roots.card*q := by
    apply (Finset.card_biUnion_le_card_mul H Prod.snd q ?_).trans_eq
    · rw [← eq,card_arms]
    · intro w hw
      rw [← eq] at hw
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
      exact blocks a ha i hi
  let choices (i : P) := if i ∈ U then V₀ else alphabet i
  have subset : A.filter (arms roots fixed slots · = H) ⊆ Fintype.piFinset choices := by
    intro f hf
    obtain ⟨hf,hcode⟩ := Finset.mem_filter.mp hf
    apply Fintype.mem_piFinset.mpr
    intro i
    by_cases hi : i ∈ U
    · rw [show choices i = V₀ from ite_eq_left hi]
      obtain ⟨j,hj,hji⟩ := Finset.mem_biUnion.mp hi
      apply Finset.mem_biUnion.mpr
      refine ⟨(j,fixed j ∪ (slots j).image f), ?_,
        Finset.mem_union_right _ (Finset.mem_image_of_mem f hji)⟩
      rw [← hcode]
      exact Finset.mem_image_of_mem (fun j => (j,fixed j ∪ (slots j).image f)) hj
    · simpa only [choices,ite_eq_right hi] using Fintype.mem_piFinset.mp (sub hf) i
  apply (Finset.card_le_card subset).trans
  rw [Fintype.card_piFinset,← Finset.prod_sdiff (Finset.subset_univ U),mul_comm]
  apply Nat.mul_le_mul
  · rw [← uc,← Finset.prod_const]
    exact Finset.prod_le_prod (fun i hi => by simpa only [choices,ite_eq_left hi] using vc)
  · have sz : (Finset.univ \ U).card = Fintype.card P-roots.card*s := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,uc]
    rw [← sz,← Finset.prod_const]
    exact Finset.prod_le_prod (fun i hi => by simpa only [choices,ite_eq_right (Finset.mem_sdiff.mp hi).2] using domains i)

/-- Number of independent uniform choices of one member from each list. -/
def choices (roots : Finset I) (H : Finset (I × Finset V)) : ℕ :=
  ∏ i ∈ roots, (H.filter (fun b => b.1 = i)).card

omit [Fintype P] [DecidableEq P] in
theorem choices_arms (roots : Finset I) (fixed : I → Finset V) (slots : I → Finset P) (a : P → V) :
    choices roots (arms roots fixed slots a) = 1 := by
  apply Finset.prod_eq_one
  intro i hi
  have row : ((arms roots fixed slots a).filter (fun b => b.1=i)) = {(i,fixed i ∪ (slots i).image a)} := by
    ext b
    simp only [Finset.mem_filter,Finset.mem_singleton]
    constructor
    · rintro ⟨hb,he⟩
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
      subst i
      rfl
    · rintro rfl
      exact ⟨Finset.mem_image_of_mem _ hi,rfl⟩
  rw [row,Finset.card_singleton]

/-- Choose independently a uniform physical member of each revealed list.
Given the chosen tuple, draw uniformly from its completions in U. Empty
lists and tuples with no completion reject. The ordinary completion universe
permits all orderings on each arm and arbitrary labels in the other slots. -/
def uniformSuccess (roots : Finset I) (fixed : I → Finset V) (slots : I → Finset P)
    (U A : Finset (P → V)) (H : Finset (I × Finset V)) : ℝ :=
  let key := arms roots fixed slots
  ∑ K ∈ A.image key, if K ⊆ H then
    (A.filter (key · = K)).card / ((choices roots H:ℝ) * (U.filter (key · = K)).card) else 0

/-- Conditional success for independent arm choices and uniform completion.
For the lower bound only singleton lists are charged. The same bound applies
if the implementation chooses any certified placement supported by the lists. -/
theorem trial (roots : Finset I) (fixed : I → Finset V) (slots : I → Finset P)
    (alphabet : P → Finset V) (U A : Finset (P → V)) (Q : Finset (I × Finset V)) {q s n : ℕ} {c : ℝ}
    (large : 2 ≤ (n:ℝ)^s) (npos : 0 < n) (cap : Q.card ≤ roots.card*n^s)
    (inside : ∀ a ∈ A, arms roots fixed slots a ⊆ Q)
    (domains : ∀ i, (alphabet i).card ≤ n) (inDomain : U ⊆ Fintype.piFinset alphabet) (sub : A ⊆ U)
    (dis : (roots : Set I).PairwiseDisjoint slots) (width : ∀ i ∈ roots, (slots i).card = s)
    (blocks : ∀ f ∈ U, ∀ i ∈ roots, (fixed i ∪ (slots i).image f).card ≤ q)
    (supply : c*(n:ℝ)^Fintype.card P ≤ A.card) :
    c*Real.exp (-2*roots.card) / (1+roots.card*q:ℝ)^(roots.card*s) ≤
      expect Q ((n:ℝ)^s)⁻¹ (uniformSuccess roots fixed slots U A) ∧
    c*Real.exp (-2*roots.card) / (1+roots.card*q:ℝ)^(roots.card*s) ≤
      prob Q ((n:ℝ)^s)⁻¹ (fun H => ∃ a ∈ A, arms roots fixed slots a ⊆ H) := by
  let key := arms roots fixed slots
  let D := (1+roots.card*q:ℝ)^(roots.card*s)
  let C := D*(n:ℝ)^(Fintype.card P-roots.card*s)
  have np : 0 < (n:ℝ) := by exact_mod_cast npos
  have dp : 0 < D := by dsimp [D]; positivity
  have cp : 0 < C := mul_pos dp (pow_pos np _)
  have l : roots.card*s ≤ Fintype.card P := by
    have h := Finset.card_le_univ (roots.biUnion slots)
    rwa [Finset.card_biUnion dis,Finset.sum_const_nat width] at h
  have scaled : c*Real.exp (-2*roots.card)/D ≤ A.card*(Real.exp (-2*roots.card)/((n:ℝ)^s)^roots.card)/C := by
    rw [le_div_iff₀ cp,← mul_div_assoc,le_div_iff₀ (pow_pos (pow_pos np _) _)]
    calc
      _ = (c*(n:ℝ)^Fintype.card P)*Real.exp (-2*roots.card) := by
        dsimp [C]
        rw [← pow_mul,Nat.mul_comm s]
        have scale : (n:ℝ)^(Fintype.card P-roots.card*s) * (n:ℝ)^(roots.card*s) =
            (n:ℝ)^Fintype.card P := by rw [← pow_add,Nat.sub_add_cancel l]
        rw [← scale]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right supply (Real.exp_pos _).le
  have cap' : (Q.card:ℝ) ≤ roots.card*(n:ℝ)^s := by exact_mod_cast cap
  have fiber (H) (hH : H ∈ A.image key) : ((U.filter (key · = H)).card:ℝ) ≤ C := by
    have h := fiber_bound roots fixed slots alphabet U domains inDomain dis width blocks H (Finset.image_subset_image sub hH)
    have bound : ((U.filter (key · = H)).card:ℝ) ≤
        (roots.card*q:ℝ)^(roots.card*s)*(n:ℝ)^(Fintype.card P-roots.card*s) := by exact_mod_cast h
    apply bound.trans
    dsimp [C,D]
    gcongr
    linarith
  have atH (H : Finset (I × Finset V)) (K : Finset (I × Finset V)) :
      0 ≤ (if K ⊆ H then ((A.filter (key · = K)).card:ℝ) /
        ((choices roots H:ℝ)*(U.filter (key · = K)).card) else 0) := by split_ifs <;> positivity
  constructor
  · apply scaled.trans (success_mass Q A key _ large cap' cp inside (fun a _ => card_arms ..)
      (fun H _ => Finset.sum_nonneg (fun K _ => atH H K)) ?_)
    intro H hH
    have single := Finset.single_le_sum (s := A.image key) (fun K _ => atH H K) hH
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hH
    simp only [key,choices_arms,Finset.Subset.refl,if_true,Nat.cast_one,one_mul] at single ⊢
    apply le_trans _ single
    have pos : 0 < ((U.filter (key · = key a)).card:ℝ) := by
      apply Nat.cast_pos.mpr
      exact Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨sub ha,rfl⟩⟩
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) pos (fiber _ (Finset.mem_image_of_mem _ ha))
  · rw [← expect_indicator]
    apply scaled.trans (success_mass Q A key _ large cap' cp inside (fun a _ => card_arms ..)
      (fun H _ => by split_ifs <;> norm_num) ?_)
    intro H hH
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hH
    rw [ite_eq_left ⟨a,ha,Finset.Subset.refl _⟩, div_le_one cp]
    exact (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ sub))).trans
      (fiber _ (Finset.mem_image_of_mem _ ha))

end DesignThresholds.ArmLists
