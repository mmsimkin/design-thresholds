module

public import DesignThresholds.PartitePivotObstacles

@[expose] public section

/-! Chronological budget of small-union and large-union pivot batches on
the partite vertex set. The separate physical part preserves the leading
power of n in every intersection class. -/
noncomputable section
open scoped Classical
namespace DesignThresholds.Precover.Partite
open Finset
variable {q n : ℕ}

/-- Number of chosen transversal blocks through a small union, at one pivot. -/
theorem small_batch (np : 0<n) (A : Finset (Row q n)) {r lam : ℕ} (rq : r≤q)
    (rank : A⊆partite q n q) (cap : ∀ f∈partite q n r, degree A f≤lam)
    (S Z : Row q n) (pivot : ∀ t∈A, S⊆t) (small : (S∪Z).card≤r) :
    (degree A Z:ℝ)≤lam*(n:ℝ)^(r-(S∪Z).card) := by
  have eq : A.filter (Z⊆·) = A.filter (S∪Z⊆·) := filter_congr (fun t ht => by
    simp [union_subset_iff,pivot t ht])
  have pos : 0<(n:ℝ)^(q-r) := pow_pos (by exact_mod_cast np) _
  have limit := Bulk.Partite.lower_forbidden_degree (ζ:=(lam:ℝ)/(n:ℝ)^(q-r)) rq rank (by positivity)
    (fun f hf => by rw [div_mul_cancel₀ _ pos.ne'];exact_mod_cast cap f hf) (S∪Z) small
  rw [show q-(S∪Z).card=(q-r)+(r-(S∪Z).card) by omega,pow_add,←mul_assoc,div_mul_cancel₀ _ pos.ne'] at limit
  change ((A.filter (Z⊆·)).card:ℝ)≤_
  rw [eq];exact limit

/-- All blocks from a batch through a large union use one common r-face. -/
theorem large_batch (A : Finset (Row q n)) {r lam : ℕ}
    (blocks : A⊆partite q n q) (cap : ∀ f∈partite q n r, degree A f≤lam) (S Z : Row q n)
    (pivot : ∀ t∈A, S⊆t) (large : r≤(S∪Z).card) : degree A Z≤lam := by
  obtain ⟨R,sub,sz⟩ := exists_subset_card_eq large
  by_cases hit : (A.filter (Z⊆·)).Nonempty
  · obtain ⟨Q,hQ⟩ := hit
    obtain ⟨used,through⟩ := mem_filter.mp hQ
    have legal := Bulk.Partite.downward (blocks used) (sub.trans (union_subset (pivot Q used) through))
    apply le_trans _ (cap R (sz ▸ legal))
    apply card_le_card
    intro t ht
    obtain ⟨tA,zt⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨tA,sub.trans (union_subset (pivot t tA) zt)⟩
  · simp [degree,not_nonempty_iff_eq_empty.mp hit]

/-- Count the small-union contributions from all processed pivots. The
intersection class (|S|, S ∩ Z) occurs in at most (r+1)2^|Z| ways. -/
theorem small_history (qp : 1≤q) (np : 0<n) (P : Finset (Row q n)) (A : Row q n→Finset (Row q n))
    (Z : Row q n) {r lam : ℕ} (rq : r≤q) {η : ℝ} (hη : 0≤η)
    (noPrior : ∀ S∈P, ¬S⊆Z) (maxRank : ∀ S∈P, S.card≤r)
    (ridge : ∀ R : Row q n, (degree (P.filter (fun S => S.card=R.card+1)) R:ℝ)≤η*n)
    (blocks : ∀ S∈P, A S⊆partite q n q) (fixed : ∀ S∈P, ∀ t∈A S, S⊆t)
    (cap : ∀ S∈P, ∀ f∈partite q n r, degree (A S) f≤lam) :
    (∑ S∈P.filter (fun S => (S∪Z).card≤r), (degree (A S) Z:ℝ)) ≤
      (r+1:ℕ)*((2:ℝ)^Z.card)*(lam*((q:ℝ)^r*η))*(n:ℝ)^(r-Z.card) := by
  classical
  let small := P.filter (fun S => (S∪Z).card≤r)
  let kinds := range (r+1) ×ˢ Z.powerset
  let tag (S : Row q n) := (S.card,S∩Z)
  have maps (S) (hS : S∈small) : tag S∈kinds := mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (maxRank S (mem_filter.mp hS).1)),mem_powerset.mpr inter_subset_right⟩
  rw [←sum_fiberwise_of_maps_to maps]
  have each (k : ℕ×Row q n) (_ : k∈kinds) :
      (∑ S∈small.filter (fun S => tag S=k), (degree (A S) Z:ℝ)) ≤ lam*((q:ℝ)^r*η)*(n:ℝ)^(r-Z.card) := by
    let F := small.filter (fun S => tag S=k)
    by_cases existsS : F.Nonempty
    · obtain ⟨S₀,h₀⟩ := existsS
      have spec (S) (hS : S∈F) : S∈P ∧ (S∪Z).card≤r ∧ S.card=k.1 ∧ S∩Z=k.2 := by
        obtain ⟨small,eq⟩ := mem_filter.mp hS
        exact ⟨(mem_filter.mp small).1,(mem_filter.mp small).2,congrArg Prod.fst eq,congrArg Prod.snd eq⟩
      obtain ⟨inP,low,j,intersection⟩ := spec S₀ h₀
      have strict : k.2.card<k.1 := by
        rw [←j,←intersection]
        apply card_lt_card
        exact Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left,fun eq =>
          noPrior S₀ inP (eq ▸ (inter_subset_right : S₀∩Z ⊆ Z))⟩
      have subsetClass : F⊆(P.filter (fun S => S.card=k.1)).filter (k.2⊆·) := by
        intro S hS
        obtain ⟨s,_,j',int⟩ := spec S hS
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨s,j'⟩,int ▸ inter_subset_left⟩
      have count := sparse_star (P.filter (fun S => S.card=k.1)) k.2 qp (j ▸ maxRank S₀ inP)
        (fun _ ht => (mem_filter.mp ht).2) hη (fun R sz => by rw [←sz]; exact ridge R) strict
      have countF := (Nat.cast_le.mpr (card_le_card subsetClass) :
        (F.card:ℝ)≤degree (P.filter (fun S => S.card=k.1)) k.2).trans count
      have shape (S) (hS : S∈F) : (S∪Z).card=(S₀∪Z).card := by
        have h := card_union_add_card_inter S Z
        have t := card_union_add_card_inter S₀ Z
        rw [(spec S hS).2.2.1,(spec S hS).2.2.2] at h
        rw [j,intersection] at t
        omega
      have bound (S) (hS : S∈F) : (degree (A S) Z:ℝ)≤lam*(n:ℝ)^(r-(S₀∪Z).card) := by
        obtain ⟨hs,sm,_,_⟩ := spec S hS
        rw [←shape S hS]
        exact small_batch np _ rq (blocks S hs) (cap S hs) S Z (fixed S hs) sm
      apply (sum_le_sum bound).trans
      rw [sum_const,nsmul_eq_mul]
      apply (mul_le_mul_of_nonneg_right countF (by positivity)).trans_eq
      have u := card_union_add_card_inter S₀ Z
      rw [j,intersection] at u
      have power : k.1-k.2.card+(r-(S₀∪Z).card)=r-Z.card := by omega
      rw [show (q:ℝ)^r*η*(n:ℝ)^(k.1-k.2.card)*(lam*(n:ℝ)^(r-(S₀∪Z).card)) =
          lam*((q:ℝ)^r*η)*((n:ℝ)^(k.1-k.2.card)*(n:ℝ)^(r-(S₀∪Z).card)) by ring,←pow_add,power]
    · change (∑ S∈F, (degree (A S) Z:ℝ)) ≤ _
      rw [not_nonempty_iff_eq_empty.mp existsS,sum_empty]
      positivity
  apply (sum_le_sum each).trans_eq
  simp [kinds,nsmul_eq_mul,mul_assoc]

private theorem capped_sum {I : Type*} (L : List I) (large : I→Prop) [DecidablePred large] (cost : I→ℝ) (t h θ b : ℝ)
    (nonneg : ∀ i∈L, 0≤cost i) (step : ∀ i∈L, large i → cost i≤b)
    (below : h≤t) (initial : h≤θ+b) (checks : budgetChecks large cost θ L t) :
    h+(L.map (fun i => if large i then cost i else 0)).sum ≤ θ+b := by
  classical
  induction L generalizing t h with
  | nil => simpa using initial
  | cons i L ih =>
    let amount := if large i then cost i else 0
    have nonnegative := nonneg i (List.mem_cons_self ..)
    have weak : amount≤cost i := by dsimp [amount]; split_ifs <;> simp_all
    have keep : h+amount≤θ+b := by
      by_cases charged : large i
      · rw [show amount=cost i from ite_eq_left charged]
        by_cases pos : 0<cost i
        · exact add_le_add (below.trans (checks.1 charged pos).le) (step i (List.mem_cons_self ..) charged)
        · rwa [show cost i=0 by linarith,add_zero]
      · simpa [amount,charged] using initial
    have tail := ih (t+cost i) (h+amount) (fun j hj => nonneg j (List.mem_cons_of_mem i hj))
      (fun j hj => step j (List.mem_cons_of_mem i hj)) (add_le_add below weak) keep checks.2
    simpa only [List.map_cons,List.sum_cons,←add_assoc] using tail

/-- Every previous batch exhausts at most λ on each r-face. The restriction
on a saturated clean Z and the lower-pivot incidence bound therefore give
the manuscript's load bound at the current prefix. -/
def budgetCoeff (q r lam : ℕ) : ℝ := (r+1:ℕ)*(2:ℝ)^r*lam*(q:ℝ)^r*q

theorem prefix_load {r lam : ℕ} (qp : 1≤q) (np : 0<n) (Z : Row q n) (L : List (Row q n))
    (nodup : L.Nodup) (A : Row q n→Finset (Row q n)) (rq : r≤q)
    (Zrank : Z.card<r) {γ : ℝ} (hγ : 0<γ) (unit : γ≤1)
    (tiny : budgetCoeff q r lam*γ ≤ 1/4) (largeN : max 1 (4*(lam:ℝ))≤γ*n)
    (survives : ∀ S∈L, ¬S⊆Z) (maxRank : ∀ S∈L, S.card≤r)
    (ridge : ∀ R : Row q n,
      (degree (L.toFinset.filter (fun S => S.card=R.card+1)) R:ℝ)≤((q:ℝ)*γ^(r+1))*n)
    (blocks : ∀ S∈L, A S⊆partite q n q) (fixed : ∀ S∈L, ∀ t∈A S, S⊆t)
    (cap : ∀ S∈L, ∀ f∈partite q n r, degree (A S) f≤lam)
    (tests : budgetChecks (fun S => r<(S∪Z).card) (fun S => (degree (A S) Z:ℝ))
      ((γ*n)^(r-Z.card)/2) L 0) :
    (∑ S∈L.toFinset, (degree (A S) Z:ℝ)) ≤ (γ*n)^(r-Z.card) := by
  classical
  let power := r-Z.card
  let M := (γ*n)^power
  have p : 1≤power := by dsimp [power]; omega
  have γn : 1≤γ*n := (le_max_left ..).trans largeN
  have multiplicity : 4*(lam:ℝ)≤M := ((le_max_right ..).trans largeN).trans (le_self_pow₀ γn (by omega : power≠0))
  have light := small_history qp np L.toFinset A Z rq (mul_nonneg (Nat.cast_nonneg q) (pow_nonneg hγ.le (r+1)))
    (fun S h => survives S (List.mem_toFinset.mp h)) (fun S h => maxRank S (List.mem_toFinset.mp h))
    ridge (fun S h => blocks S (List.mem_toFinset.mp h)) (fun S h => fixed S (List.mem_toFinset.mp h))
    (fun S h => cap S (List.mem_toFinset.mp h))
  have smallCharge : (∑ S∈L.toFinset.filter (fun S => (S∪Z).card≤r), (degree (A S) Z:ℝ)) ≤ M/4 := by
    apply light.trans
    have size : (2:ℝ)^Z.card≤2^r := pow_le_pow_right₀ (by norm_num) Zrank.le
    have extra : γ^(r+1)≤γ^power*γ := by
      rw [←pow_succ]
      exact pow_le_pow_of_le_one hγ.le unit (by dsimp [power]; omega)
    calc
      _ ≤ (r+1:ℕ)*(2:ℝ)^r*(lam*((q:ℝ)^r*((q:ℝ)*(γ^power*γ))))*(n:ℝ)^power := by gcongr
      _ = (budgetCoeff q r lam*γ)*M := by dsimp [M,budgetCoeff]; rw [mul_pow]; ring
      _ ≤ 1/4*M := mul_le_mul_of_nonneg_right tiny (by dsimp [M]; positivity)
      _ = _ := by ring
  have M0 : 0≤M := by dsimp [M]; positivity
  have heavy := capped_sum L (fun S => r<(S∪Z).card) (fun S => (degree (A S) Z:ℝ))
    0 0 (M/2) lam (fun _ _ => Nat.cast_nonneg _) (fun S h more =>
      Nat.cast_le.mpr (large_batch _ (blocks S h) (cap S h) S Z (fixed S h) more.le))
    le_rfl (by positivity) tests
  rw [zero_add,←List.sum_toFinset _ nodup] at heavy
  rw [←sum_filter (fun S => r<(S∪Z).card) (fun S => (degree (A S) Z:ℝ))] at heavy
  have split := sum_filter_add_sum_filter_not L.toFinset (fun S => (S∪Z).card≤r) (fun S => (degree (A S) Z:ℝ))
  simp only [not_le] at split
  change _ ≤ M
  linarith

end DesignThresholds.Precover.Partite
