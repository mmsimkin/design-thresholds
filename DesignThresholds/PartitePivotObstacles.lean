module

public import DesignThresholds.PartiteCleanLink
public import DesignThresholds.ReplacementLoads

@[expose] public section

/-! Counts of actual physical extensions lost to a sparse family of obstacles
or to the saturation rule. -/
noncomputable section
open scoped Classical
namespace DesignThresholds.Precover.Partite
open Finset Cascade
variable {q n : ℕ}

/-- Blocks through E meeting an obstacle which is not already contained in E. -/
def obstructed (E : Row q n) (F : Finset (Row q n)) :=
  (star (partite q n q) E).filter (fun Q => ∃ Z∈F, Z⊆Q ∧ ¬Z⊆E)

/-- Sum over the obstacle's size and exact intersection with the base E.
Oversized unions cannot belong to an actual physical q-block. -/
theorem obstruction_count {k : ℕ} (E : Row q n) (F : Finset (Row q n))
    (rank : ∀ Z∈F, Z.card≤k) {δ : ℝ} (hδ : 0≤δ)
    (loads : ∀ j≤k, ∀ C⊆E, C.card<j →
      (degree (F.filter (fun Z => Z.card=j)) C:ℝ) ≤ δ*(n:ℝ)^(j-C.card)) :
    ((obstructed E F).card:ℝ) ≤ (k+1:ℕ)*(2:ℝ)^E.card*δ*(n:ℝ)^(q-E.card) := by
  classical
  let kinds := range (k+1) ×ˢ E.powerset
  let obstacles (t : ℕ×Row q n) := F.filter (fun Z =>
    Z.card=t.1 ∧ Z∩E=t.2 ∧ ¬Z⊆E ∧ (Z∪E).card≤q)
  let hosts (Z : Row q n) := star (partite q n q) (Z∪E)
  have cover : obstructed E F ⊆ kinds.biUnion (fun t => (obstacles t).biUnion hosts) := by
    intro Q hQ
    obtain ⟨through,Z,mem,inside,different⟩ := mem_filter.mp hQ
    obtain ⟨block,root⟩ := mem_filter.mp through
    have both := union_subset inside root
    refine mem_biUnion.mpr ⟨(Z.card,Z∩E),mem_product.mpr ⟨mem_range.mpr (by have := rank Z mem; omega),
      mem_powerset.mpr inter_subset_right⟩,mem_biUnion.mpr ⟨Z,mem_filter.mpr ⟨mem,rfl,rfl,different,
      (card_le_card both).trans_eq ((mem_partite.mp block).1)⟩,mem_filter.mpr ⟨block,both⟩⟩⟩
  have each (t : ℕ×Row q n) (ht : t∈kinds) :
      (((obstacles t).biUnion hosts).card:ℝ) ≤ δ*(n:ℝ)^(q-E.card) := by
    by_cases any : (obstacles t).Nonempty
    · obtain ⟨Z,hZ⟩ := any
      have spec (Y) (hY : Y∈obstacles t) :
          Y∈F ∧ Y.card=t.1 ∧ Y∩E=t.2 ∧ ¬Y⊆E ∧ (Y∪E).card≤q := mem_filter.mp hY
      obtain ⟨inF,zt,eq,off,fit⟩ := spec Z hZ
      have strict : t.2.card<t.1 := by
        rw [←eq,←zt]
        apply card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left,?_⟩)
        intro same
        exact off (same ▸ (inter_subset_right : Z∩E⊆E))
      have count := loads t.1 (by rw [←zt]; exact rank Z inF) t.2 (mem_powerset.mp (mem_product.mp ht).2) strict
      have small : obstacles t⊆(F.filter (fun Y => Y.card=t.1)).filter (t.2⊆·) := by
        intro Y hY
        obtain ⟨hy,sz,int,_⟩ := spec Y hY
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨hy,sz⟩,int ▸ inter_subset_left⟩
      have count' := (Nat.cast_le (α:=ℝ).mpr (card_le_card small)).trans count
      let m := q-(Z∪E).card
      have geometry := card_union_add_card_inter Z E
      rw [eq,zt] at geometry
      have space : t.1-t.2.card+m = q-E.card := by dsimp [m]; omega
      have per (Y) (hY : Y∈obstacles t) : (hosts Y).card≤n^m := by
        obtain ⟨_,sz,int,_,good⟩ := spec Y hY
        have geom := card_union_add_card_inter Y E
        rw [int,sz] at geom
        have same : (Y∪E).card=(Z∪E).card := by omega
        dsimp only [hosts]
        rw [card_partite_star,same]
        split_ifs <;> first | exact le_rfl | exact Nat.zero_le _
      have unionBound := card_biUnion_le_card_mul _ _ _ per
      calc _ ≤ ((obstacles t).card:ℝ)*(n:ℝ)^m := by exact_mod_cast unionBound
           _ ≤ (δ*(n:ℝ)^(t.1-t.2.card))*(n:ℝ)^m := mul_le_mul_of_nonneg_right count' (by positivity)
           _ = _ := by rw [mul_assoc,←pow_add,space]
    · simp [not_nonempty_iff_eq_empty.mp any]
      positivity
  have bound := (card_le_card cover).trans card_biUnion_le
  calc _ ≤ ∑ t∈kinds,(((obstacles t).biUnion hosts).card:ℝ) := by exact_mod_cast bound
       _ ≤ ∑ _t∈kinds,δ*(n:ℝ)^(q-E.card) := sum_le_sum each
       _ = _ := by simp [kinds,nsmul_eq_mul,mul_assoc]

/-- A family whose ridge load is b n has O_q(b n^(j-|C|)) members
through a smaller set. The constant reflects the q available parts. -/
theorem sparse_star {k j : ℕ} (P : Finset (Row q n)) (C : Row q n) (qp : 1≤q) (jk : j≤k)
    (rank : ∀S∈P,S.card=j) {δ : ℝ} (dn : 0≤δ)
    (ridge : ∀R : Row q n,R.card+1=j → (degree P R:ℝ)≤δ*n) (small : C.card<j) :
    (degree P C:ℝ) ≤ (q:ℝ)^k*δ*(n:ℝ)^(j-C.card) := by
  have h := Template.occurrences_through P id C (j:=j-1) (by omega)
    (fun t ht => by rw [id_eq,rank t ht];omega) (fun R size _ => ridge R (by omega))
  have chooseBound : (q*n-C.card).choose (j-1-C.card) ≤ (q*n)^(j-1-C.card) :=
    (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left (Nat.sub_le ..) _)
  have castBound : (((q*n-C.card).choose (j-1-C.card)):ℝ)≤((q:ℝ)*n)^(j-1-C.card) := by exact_mod_cast chooseBound
  simp only [Fintype.card_prod,Fintype.card_fin,id_eq] at h
  apply h.trans ((mul_le_mul_of_nonneg_right castBound (mul_nonneg dn (Nat.cast_nonneg n))).trans ?_)
  have qq : (q:ℝ)^(j-1-C.card)≤(q:ℝ)^k := pow_le_pow_right₀ (by exact_mod_cast qp) (by omega)
  rw [mul_pow,show j-C.card=(j-1-C.card)+1 by omega,pow_succ]
  calc _ ≤ ((q:ℝ)^k*(n:ℝ)^(j-1-C.card))*(δ*n) := by gcongr
       _ = _ := by ring

theorem sparse_obstruction {k : ℕ} (E : Row q n) (F : Finset (Row q n)) (qp : 1≤q)
    (rank : ∀ Z∈F, Z.card≤k) {δ : ℝ} (hδ : 0≤δ)
    (ridge : ∀ C : Row q n, extensionLoad F C≤δ*n) :
    ((obstructed E F).card:ℝ) ≤ (k+1:ℕ)*(2:ℝ)^E.card*((q:ℝ)^k*δ)*(n:ℝ)^(q-E.card) := by
  apply obstruction_count E F rank (by positivity)
  intro j jk C _ lt
  apply sparse_star _ C qp jk (fun _ h => (mem_filter.mp h).2) hδ _ lt
  intro R sz
  have eq : (F.filter (fun Z=>Z.card=j)).filter (R⊆·) = F.filter (fun Z=>Z.card=R.card+1 ∧ R⊆Z) := by
    ext t;simp [sz,and_assoc]
  rw [degree,eq]
  exact ridge R

/-- Saturated lower sets, with precisely the manuscript's half-budget. -/
def saturated (r : ℕ) (γ : ℝ) (A : Finset (Row q n)) :=
  univ.filter (fun Z : Row q n => Z.card<r ∧ (γ*n)^(r-Z.card)/2≤degree A Z)

/-- The budget rule excludes O_q(γ n^(q-r)) physical extensions at each
positive face. Only smaller subsets of the base are used to charge the loss. -/
theorem saturated_obstruction {r : ℕ} (A : Finset (Row q n)) (blocks : A⊆partite q n q)
    (E : Row q n) (er : E.card=r) {γ : ℝ} (hg : 0<γ) (unit : γ≤1) (hn : 0<n)
    (load : ∀ C⊆E, C.card<r → (degree A C:ℝ)≤(γ*n)^(r-C.card)) :
    ((obstructed E (saturated r γ A)).card:ℝ) ≤
      (r+1:ℕ)*(2:ℝ)^r*(2*(2:ℝ)^q*γ)*(n:ℝ)^(q-r) := by
  rw [←er] at *
  apply obstruction_count E _ (fun Z h => (mem_filter.mp h).2.1.le) (by positivity)
  intro j jr C sub strict
  let threshold := (γ*n)^(E.card-j)/2
  let sat := (univ.powersetCard j).filter (fun Z : Row q n => C⊆Z ∧ threshold≤degree A Z)
  have included : ((saturated E.card γ A).filter (fun Z => Z.card=j)).filter (C⊆·) ⊆ sat := by
    intro Z hz
    obtain ⟨m,inc⟩ := mem_filter.mp hz
    obtain ⟨satZ,sz⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,sz⟩,inc,by simpa only [threshold,sz] using (mem_filter.mp satZ).2.2⟩
  have bound : (sat.card:ℝ)*threshold ≤ (degree A C:ℝ)*((q-C.card).choose (j-C.card)) :=
    Replacement.saturated_extensions id A univ C q j (fun Q hQ => (mem_partite.mp (blocks hQ)).1) threshold
  have test := load C sub (lt_of_lt_of_le strict jr)
  have pos : 0<threshold := by dsimp [threshold]; positivity
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have cb : (((q-C.card).choose (j-C.card)):ℝ)≤(2:ℝ)^q := by
    exact_mod_cast (Nat.choose_le_two_pow ..).trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
  have gpow : γ^(j-C.card)≤γ := by simpa using pow_le_pow_of_le_one hg.le unit (by omega : 1≤j-C.card)
  apply (Nat.cast_le (α:=ℝ).mpr (card_le_card included)).trans
  apply le_of_mul_le_mul_right _ pos
  apply bound.trans ((mul_le_mul test cb (Nat.cast_nonneg _) (by positivity)).trans ?_)
  rw [show E.card-C.card=(j-C.card)+(E.card-j) by omega,pow_add,mul_pow γ n (j-C.card)]
  dsimp [threshold]
  calc
    _ ≤ γ*(n:ℝ)^(j-C.card)*(γ*n)^(E.card-j)*(2:ℝ)^q := by gcongr
    _ = _ := by ring

end DesignThresholds.Precover.Partite
