module

public import DesignThresholds.TransportLoads
public import DesignThresholds.ParentLoads
public import DesignThresholds.Robust
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace DesignThresholds.Template
open Filter

/-- Uniform complete-host input to the physical transport at the start of §4.
The same candidate finset is used for every divisible leftover. -/
structure AbstractOrdinary {n : ℕ} (q r B : ℕ) (X Y blocks : Finset (Finset (Fin n))) : Prop where
  reserve_rank : X ⊆ ordinary n r
  disjoint : Disjoint X Y
  uniform : Y ⊆ ordinary n r
  blocks_sub : blocks ⊆ ordinary n q
  supported : ∀ Q∈blocks, Q.powersetCard r ⊆ X∪Y
  face_load : ∀ f∈X∪Y, (blocks.filter (f∈Finset.powersetCard r ·)).card ≤ B
  one : ∀ Q∈blocks, ((Q.powersetCard r).filter (· ∈ X)).card ≤ 1
  leftovers : ∀ L⊆X, Robust.OrdinaryDivisible q r n (fun f => if f∈L then 1 else 0) →
    ∃ chosen ⊆ blocks, Shared.Matching (Finset.powersetCard r) chosen ∧
      Shared.covered (Finset.powersetCard r) chosen = L∪Y

/-- The secondary term of the refined absorption bound is uniformly small at
large n, including rank one. -/
theorem absorption_floor_eventually {r : ℕ} (hr : 0<r) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1-1/(r:ℝ))*Real.log n ≤ ε*n := by
  have hp : 0 < 1/(r:ℝ) := by positivity
  have logsmall := (isLittleO_log_rpow_atTop hp).bound he
  filter_upwards [tendsto_natCast_atTop_atTop.eventually logsmall,eventually_ge_atTop 1] with n hn hn1
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn1
  have npos : 0 < (n:ℝ) := lt_of_lt_of_le zero_lt_one n1
  simp only [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg n1),abs_of_nonneg (Real.rpow_nonneg npos.le _)] at hn
  calc
    _ ≤ (n:ℝ)^(1-1/(r:ℝ))*(ε*(n:ℝ)^(1/(r:ℝ))) :=
      mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg npos.le _)
    _ = ε*((n:ℝ)^(1-1/(r:ℝ))*(n:ℝ)^(1/(r:ℝ))) := by ring
    _ = ε*n := by rw [← Real.rpow_add npos,sub_add_cancel,Real.rpow_one]

/-- The complete host has one distinct edge for each extension of a ridge.
The deficit r−1 fits the fixed minimum-degree tolerance eventually. -/
theorem complete_ridge_eventually (r : ℕ) {β : ℝ} (hb : 0<β) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset (Fin n), S.card+1=r →
      (1-β)*n ≤ (degree (ordinary n r) S:ℝ) := by
  obtain ⟨N,hN⟩ := exists_nat_ge ((r:ℝ)/β)
  filter_upwards [eventually_ge_atTop (max N r)] with n hn
  intro S sz
  have hNr : N≤n := (le_max_left ..).trans hn
  have rn : r≤n := (le_max_right ..).trans hn
  have small : (r:ℝ)≤(n:ℝ)*β := (div_le_iff₀ hb).mp (hN.trans (by exact_mod_cast hNr))
  change _ ≤ ((star (ordinary n r) S).card:ℝ)
  rw [card_ordinary_star S (by omega),show r-S.card=1 by omega,Nat.choose_one_right,
    Nat.cast_sub (by omega : S.card≤n)]
  have sc : (S.card:ℝ) ≤ r := by exact_mod_cast (show S.card≤r by omega)
  nlinarith only [small,sc]

theorem indicator_incidence {n r : ℕ} (L : Finset (Finset (Fin n))) (rank : L⊆ordinary n r)
    (S : Finset (Fin n)) :
    (∑ f∈star (ordinary n r) S, if f∈L then (1:ℕ) else 0) = degree L S := by
  classical
  rw [← Finset.sum_filter]
  have eq : (star (ordinary n r) S).filter (· ∈ L) = star L S := by
    ext f
    simp only [star,Finset.mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨rank h.1,h.2⟩,h.1⟩⟩
  rw [eq]
  simp [degree,star]

/-- The fixed block family is sparse at every ridge as well as bounded at
each full face. The degree counts every block in the family, independently
of which admissible leftover will be served. -/
theorem AbstractOrdinary.ridge_load {n q r B : ℕ} (rq : r≤q) {X Y blocks : Finset (Finset (Fin n))}
    (T : AbstractOrdinary q r B X Y blocks) {ε : ℝ}
    (boundX : ∀ S : Finset (Fin n), S.card+1=r → (degree X S:ℝ) ≤ ε*n)
    (boundY : ∀ S : Finset (Fin n), S.card+1=r → (degree Y S:ℝ) ≤ B*ε*n)
    (S : Finset (Fin n)) (sz : S.card+1=r) :
    (degree (X∪Y) S:ℝ) ≤ (B+1:ℝ)*ε*n ∧
    (degree blocks S:ℝ) ≤ ((B:ℝ)+1)*B*ε*n := by
  classical
  have union : degree (X∪Y) S ≤ degree X S + degree Y S := by
    simp only [degree,Finset.filter_union]
    exact Finset.card_union_le ..
  have u : (degree (X∪Y) S:ℝ) ≤ (B+1:ℝ)*ε*n := by
    have h := Nat.cast_le (α := ℝ).mpr union
    push_cast at h
    exact h.trans ((add_le_add (boundX S sz) (boundY S sz)).trans_eq (by ring))
  refine ⟨u,?_⟩
  have card := lower_from_face_support blocks id (X∪Y) S (r:=r) (B:=B) (by omega)
    (fun Q hQ => rq.trans_eq (mem_ordinary.mp (T.blocks_sub hQ)).symm)
    (fun Q hQ => T.supported Q hQ)
    (fun f hf => by
      have good : f.card=r := mem_ordinary.mp ((Finset.union_subset T.reserve_rank T.uniform) hf)
      apply (Finset.card_le_card ?_).trans (T.face_load f hf)
      intro Q hQ
      obtain ⟨hQ,sub⟩ := Finset.mem_filter.mp hQ
      exact Finset.mem_filter.mpr ⟨hQ,Finset.mem_powersetCard.mpr ⟨sub,good⟩⟩)
  have out := Nat.cast_le (α := ℝ).mpr card
  push_cast at out
  exact out.trans ((mul_le_mul_of_nonneg_right u (Nat.cast_nonneg _)).trans_eq (by ring))

/-- Every abstract candidate through a lower face is charged to a support
r-face through it. This gives the initial list size at the empty query and
the recursive dependency cost at a hit record of rank c. -/
theorem AbstractOrdinary.lower_candidate_load {n q r B : ℕ} (rq : r≤q) {X Y blocks : Finset (Finset (Fin n))}
    (T : AbstractOrdinary q r B X Y blocks) {ε : ℝ} (hε : 0≤ε)
    (boundX : ∀ S : Finset (Fin n), S.card+1=r → (degree X S:ℝ) ≤ ε*n)
    (boundY : ∀ S : Finset (Fin n), S.card+1=r → (degree Y S:ℝ) ≤ B*ε*n)
    (C : Finset (Fin n)) (sz : C.card<r) :
    (degree blocks C:ℝ) ≤ (((B:ℝ)+1)*B)*ε*(n:ℝ)^(r-C.card) := by
  classical
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_le C.card |>.trans_lt sz))
  have cap := Replacement.below_ridge (X∪Y) (Finset.union_subset T.reserve_rank T.uniform)
    (a := ((B:ℝ)+1)*ε) (by positivity)
    (fun S (hs : S.card=h) => (T.ridge_load rq boundX boundY S (by omega)).1) C (by omega)
  have count := lower_from_face_support blocks id (X∪Y) C (r:=h+1) (B:=B) sz.le
    (fun Q hQ => rq.trans_eq (mem_ordinary.mp (T.blocks_sub hQ)).symm)
    (fun Q hQ => T.supported Q hQ)
    (fun f hf => by
      have good := mem_ordinary.mp ((Finset.union_subset T.reserve_rank T.uniform) hf)
      apply (Finset.card_le_card ?_).trans (T.face_load f hf)
      intro Q hQ
      obtain ⟨hQ,sub⟩ := Finset.mem_filter.mp hQ
      exact Finset.mem_filter.mpr ⟨hQ,Finset.mem_powersetCard.mpr ⟨sub,good⟩⟩)
  have out := Nat.cast_le (α := ℝ).mpr count
  push_cast at out
  exact out.trans ((mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg B)).trans_eq (by ring))

/-- The abstract decomposition for every surviving admissible L uses only
candidates eligible after deletions from the initial reserve. -/
theorem AbstractOrdinary.surviving_leftovers {n q r B : ℕ} {X Y blocks : Finset (Finset (Fin n))}
    (T : AbstractOrdinary q r B X Y blocks) (live L : Finset (Finset (Fin n)))
    (current : live⊆X) (sub : L⊆live)
    (div : Robust.OrdinaryDivisible q r n (fun f => if f∈L then 1 else 0)) :
    ∃ chosen⊆eligible blocks (Finset.powersetCard r) X live,
      Shared.Matching (Finset.powersetCard r) chosen ∧ Shared.covered (Finset.powersetCard r) chosen=Y∪L := by
  obtain ⟨chosen,h,m,cv⟩ := T.leftovers L (sub.trans current) div
  rw [Finset.union_comm] at cv
  exact ⟨chosen,decomposition_survives blocks chosen _ X live Y L h sub T.disjoint.symm cv,m,cv⟩

/-- The finite dense-host conclusion supplied by the external refined
omni-absorber theorem. The host and the reserve are arbitrary simple families.
D bounds the physical reserve's ridge degree. -/
def DenseOrdinaryOmni (q r B : ℕ) (β : ℝ) : Prop :=
  ∀ (n : ℕ) (G X : Finset (Finset (Fin n))) (D : ℝ), G⊆ordinary n r → X⊆G → 0≤D →
    (∀ S : Finset (Fin n), S.card+1=r → (1-β)*n≤(degree G S:ℝ)) →
    (∀ S : Finset (Fin n), S.card+1=r → (degree X S:ℝ)≤D) → D≤n/B →
    ∃ Y blocks : Finset (Finset (Fin n)), AbstractOrdinary q r B X Y blocks ∧ Y⊆G ∧
      ∀ S : Finset (Fin n), S.card+1=r →
        (degree Y S:ℝ)≤B*max D ((n:ℝ)^(1-1/(r:ℝ))*Real.log n)

/-- Specialization of the dense-host omni-absorber estimate to the complete
host, retaining the ordinary choice τ=ε and one common candidate family.
The external theorem is an explicit hypothesis of this implication. -/
theorem abstract_ordinary_of_dense {q r B : ℕ} (hr : 0<r) (rq : r≤q)
    {β : ℝ} (hb : 0<β) (dp : DenseOrdinaryOmni q r B β) {ε : ℝ} (he : 0<ε) (small : ε≤1/B) :
    ∀ᶠ n : ℕ in atTop, ∀ X⊆ordinary n r,
      (∀ S : Finset (Fin n), S.card+1=r → (degree X S:ℝ)≤ε*n) →
      ∃ Y blocks : Finset (Finset (Fin n)), AbstractOrdinary q r B X Y blocks ∧
        (∀ S : Finset (Fin n), S.card+1=r → (degree Y S:ℝ)≤B*ε*n) ∧
        ∀ S : Finset (Fin n), S.card+1=r →
          (degree (X∪Y) S:ℝ)≤((B:ℝ)+1)*ε*n ∧ (degree blocks S:ℝ)≤((B:ℝ)+1)*B*ε*n := by
  filter_upwards [absorption_floor_eventually hr he,complete_ridge_eventually r hb] with n floor complete
  intro X rank sparse
  have cap : ε*(n:ℝ)≤n/B := by
    have le := mul_le_mul_of_nonneg_right small (Nat.cast_nonneg n)
    rwa [one_div_mul_eq_div] at le
  obtain ⟨Y,blocks,t,_,deg⟩ := dp n (ordinary n r) X (ε*n) (Finset.Subset.refl _)
    rank (mul_nonneg he.le (Nat.cast_nonneg n)) complete sparse cap
  have sparseY (S : Finset (Fin n)) (sz : S.card+1=r) : (degree Y S:ℝ)≤B*ε*n := by
    rw [mul_assoc]
    exact (deg S sz).trans (mul_le_mul_of_nonneg_left (max_le (le_refl _) floor) (Nat.cast_nonneg _))
  exact ⟨Y,blocks,t,sparseY,t.ridge_load rq sparse sparseY⟩

end DesignThresholds.Template
