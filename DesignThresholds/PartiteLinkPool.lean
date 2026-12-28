module

public import DesignThresholds.PartiteSharingDegrees

@[expose] public section

/-! The two load estimates when sharing fresh labels across links in Appendix A.3. -/
noncomputable section
namespace DesignThresholds.PartiteList.Sharing
open Finset
open scoped Classical
variable {ι I O V : Type*} [Fintype ι] [Fintype I] [Fintype O] [Fintype V]

private theorem regular_mean (lists : I → (ι → O ⊕ V) → ℕ) (t : Test ι O V)
    (h n : ℕ) {D ξ : ℝ} (dp : 1 ≤ D) (xp : 0 ≤ ξ) (np : 0 < n)
    (links : Fintype.card I ≤ n) (alphabet : (Fintype.card (O ⊕ V) : ℝ) ≤ D*n)
    (pool : n ≤ Fintype.card V) (room : h ≤ Fintype.card ι)
    (ridge : ∀ i (S : Finset ι), S.card = h → ∀ u, ((project S (lists i) u : ℕ) : ℝ) ≤ ξ*n)
    (few : (scope (strip t)).card ≤ h) (size : (scope t).card ≤ h+2) :
    (((∑ i, oldCount (lists i) t : ℕ) : ℝ) * (Fintype.card V:ℝ)⁻¹^(fresh t).card) ≤
      D^h*ξ*(n:ℝ)^(h+2-(scope t).card) := by
  let j := (scope (strip t)).card
  let s := (fresh t).card
  let k := (scope t).card
  have split : j+s=k := split_scope t
  have powEq : h+2-k+s = h-j+2 := by dsimp [j,s,k] at *;omega
  have nn : (0:ℝ) < n := Nat.cast_pos.mpr np
  have dd : 0 ≤ D := zero_le_one.trans dp
  have per (i : I) : (oldCount (lists i) t : ℝ) ≤ (D*n)^(h-j) * (ξ*n) := by
    rw [old_eq]
    have raw := lower_rank (lists i) (strip t) few room
      (fun a ha => (congrArg (fun z : ℕ => (z:ℝ)) (raw_project (lists i) a)).le.trans (ridge i _ ha _))
    exact raw.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) alphabet _) (mul_nonneg xp nn.le))
  have sumBound : ((∑ i, oldCount (lists i) t : ℕ):ℝ) ≤ n*(D*n)^(h-j)*(ξ*n) := by
    rw [Nat.cast_sum]
    apply (sum_le_sum (fun i (_ : i∈univ) => per i)).trans
    rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc (n:ℝ)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr links) (by positivity)
  change _ * (Fintype.card V:ℝ)⁻¹^s ≤ D^h*ξ*(n:ℝ)^(h+2-k)
  rw [inv_pow,←div_eq_mul_inv,div_le_iff₀ (pow_pos (nn.trans_le (Nat.cast_le.mpr pool)) s)]
  refine sumBound.trans ?_
  calc (n:ℝ)*(D*n)^(h-j)*(ξ*n) = D^(h-j)*ξ*(n:ℝ)^(h-j+2) := by
         rw [mul_pow,pow_add];ring
       _ ≤ D^h*ξ*(n:ℝ)^(h-j+2) := by
         exact mul_le_mul_of_nonneg_right
           (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ dp (Nat.sub_le h j)) xp) (by positivity)
       _ = D^h*ξ*(n:ℝ)^(h+2-k)*(n:ℝ)^s := by rw [mul_assoc (D^h*ξ),←pow_add, powEq]
       _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nn.le (Nat.cast_le.mpr pool) s) (by positivity)

private theorem exceptional_mean (lists : I → (ι → O ⊕ V) → ℕ) (t : Test ι O V) {n : ℕ} {A : ℝ}
    (np : 0 < n) (ap : 0 ≤ A) (pool : n ≤ Fintype.card V) (one : (fresh t).card = 1)
    (old : ((∑ i, oldCount (lists i) t : ℕ):ℝ) ≤ A*n) :
    (((∑ i, oldCount (lists i) t : ℕ) : ℝ) * (Fintype.card V:ℝ)⁻¹^(fresh t).card) ≤ A := by
  rw [one,pow_one,←div_eq_mul_inv,div_le_iff₀ (Nat.cast_pos.mpr (np.trans_le pool))]
  exact old.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr pool) ap)

/-- An actual common-pool relabelling for all prescriptions at ranks h+1 and
h+2 that meet the fresh pool. For at most h old coordinates, a ridge bound in
each link controls the mean. With h+1 old coordinates, the aggregate old-face
bound controls the mean contributed by the last fresh coordinate. -/
theorem link_pool [Nonempty V] (lists : I → (ι → O ⊕ V) → ℕ)
    (h n : ℕ) {D ξ A H : ℝ} (dp : 1 ≤ D) (xp : 0 ≤ ξ) (ap : 0 ≤ A) (hp : 0 < H) (np : 0 < n)
    (links : Fintype.card I ≤ n) (alphabet : (Fintype.card (O ⊕ V):ℝ) ≤ D*n)
    (pool : n ≤ Fintype.card V) (room : h ≤ Fintype.card ι)
    (ridge : ∀ i (S : Finset ι), S.card = h → ∀ u, ((project S (lists i) u : ℕ) : ℝ) ≤ ξ*n)
    (face : ∀ i (S : Finset ι), S.card = h+1 → ∀ u, ((project S (lists i) u : ℕ) : ℝ) ≤ H)
    (old : ∀ t : Test ι O V, (scope (strip t)).card = h+1 → ((∑ i, oldCount (lists i) t:ℕ):ℝ) ≤ A*n) :
    ∃ draw : I → Draw ι V, ∀ t : Test ι O V, h+1 ≤ (scope t).card → (scope t).card ≤ h+2 →
      (fresh t).Nonempty → ((∑ i, load (lists i) (draw i) t : ℕ):ℝ) ≤
        2 * (if (scope (strip t)).card ≤ h then D^h*ξ*(n:ℝ)^(h+2-(scope t).card) else A) +
          H * Real.log ((Fintype.card (Test ι O V):ℝ)+1) := by
  let tests := univ.filter (fun t : Test ι O V => h+1 ≤ (scope t).card ∧ (scope t).card ≤ h+2 ∧ (fresh t).Nonempty)
  have cap (t) (ht : t∈tests) (i : I) (u : Test ι O V) (eq : scope u = scope t) :
      (raw (lists i) u:ℝ) ≤ H := by
    apply upper_rank (lists i) u (r := h+1) (by rw [eq];exact (mem_filter.mp ht).2.1)
    intro s hs
    rw [raw_project]
    exact face i _ hs _
  obtain ⟨draw,ok⟩ := share lists tests H hp cap
  refine ⟨draw,fun t lo hi freshYes => ?_⟩
  have ht : t∈tests := mem_filter.mpr ⟨mem_univ _,lo,hi,freshYes⟩
  have avg : (((∑ i,oldCount (lists i) t : ℕ):ℝ) * (Fintype.card V:ℝ)⁻¹^(fresh t).card) ≤
      (if (scope (strip t)).card ≤ h then D^h*ξ*(n:ℝ)^(h+2-(scope t).card) else A) := by
    split_ifs with small
    · exact regular_mean lists t h n dp xp np links alphabet pool room ridge small hi
    · have many := card_pos.mpr freshYes
      have split := split_scope t
      exact exceptional_mean lists t np ap pool (by omega) (old t (by omega))
  have testLog : Real.log ((tests.card:ℝ)+1) ≤ Real.log ((Fintype.card (Test ι O V):ℝ)+1) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right (card_le_univ tests) 1)
  exact (ok t ht).trans (by
    rw [mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left avg (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left testLog hp.le))

end DesignThresholds.PartiteList.Sharing
