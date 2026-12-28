module

public import DesignThresholds.PivotHistory
public import DesignThresholds.TemplateUpdates

@[expose] public section

/-! The ordinary pivot geometry of §3. All degree estimates count actual
sets and blocks, including when a pivot is a singleton. -/
noncomputable section
open scoped Classical
namespace DesignThresholds.Precover
open Finset

variable {n r : ℕ}

def minimalPivot (O D : Set (Finset (Fin n))) (S : Finset (Fin n)) : Prop :=
  S∈O ∧ S∉D ∧ ∀ I⊂S, I∈D

def pivots (O D : Set (Finset (Fin n))) (damaged : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) := univ.filter (minimalPivot O D) ∪ damaged

theorem pivot_proper {O D : Set (Finset (Fin n))} {damaged : Finset (Finset (Fin n))}
    (clean : ∀ S∈damaged, Robust.GoodFace D S) {S} (pivot : S∈pivots O D damaged) :
    ∀ I⊂S, I∈D := by
  rcases mem_union.mp pivot with x|x
  · exact (mem_filter.mp x).2.2.2
  · exact clean S x

/-- A pivot which was a proper subset of another one would already be in
the maintained complex. Rank-r damaged pivots are distinct from lower pivots. -/
theorem pivot_antichain {O D : Set (Finset (Fin n))} {damaged : Finset (Finset (Fin n))}
    (height : ∀ Z∈D, Z.card<r) (rank : damaged⊆ordinary n r)
    (clean : ∀ S∈damaged, Robust.GoodFace D S) {S T} (s : S∈pivots O D damaged)
    (t : T∈pivots O D damaged) (st : S⊆T) : S=T := by
  by_contra ne
  have good := pivot_proper clean t S (Finset.ssubset_iff_subset_ne.mpr ⟨st,ne⟩)
  rcases mem_union.mp s with z|z
  · exact (mem_filter.mp z).2.2.1 good
  · exact (height S good).ne (mem_ordinary.mp (rank z))

/-- Extension counts by vertices and by (j+1)-sets agree exactly. -/
theorem extension_degree (C : Finset (Fin n)) (P : Finset (Fin n)→Prop) [DecidablePred P] :
    degree ((ordinary n (C.card+1)).filter P) C =
      (univ.filter (fun v => v∉C ∧ P (insert v C))).card := by
  classical
  have eq : (((ordinary n (C.card+1)).filter P).filter (C⊆·)) =
      (univ.filter (fun v => v∉C ∧ P (insert v C))).image (fun v => insert v C) := by
    ext S
    simp only [mem_filter,mem_ordinary,mem_image,mem_univ,true_and]
    constructor
    · rintro ⟨⟨sz,ps⟩,sub⟩
      have one : (S\C).card=1 := by rw [card_sdiff_of_subset sub,sz]; omega
      obtain ⟨v,ev⟩ := card_eq_one.mp one
      have h : v∈S\C := ev ▸ mem_singleton_self v
      have setEq : insert v C=S := by
        rw [←singleton_union,←ev,sdiff_union_of_subset sub]
      exact ⟨v,⟨(mem_sdiff.mp h).2,setEq ▸ ps⟩,setEq⟩
    · rintro ⟨v,⟨off,ps⟩,rfl⟩
      exact ⟨⟨card_insert_of_notMem off,ps⟩,subset_insert ..⟩
  rw [degree,eq]
  apply card_image_of_injOn
  intro x hx y hy same
  change insert x C = insert y C at same
  have mem : x∈(univ.filter (fun v => v∉C ∧ P (insert v C))) := hx
  exact (mem_insert.mp (same ▸ mem_insert_self x C : x∈insert y C)).resolve_right (mem_filter.mp mem).2.1

/-- The last vertex of each minimal bad face is one of the specified
defective one-vertex extensions. This gives the same ridge cap at every
pivot rank, before any pivot is processed. -/
theorem pivot_ridge {O D : Set (Finset (Fin n))} {damaged : Finset (Finset (Fin n))} {η : ℝ}
    (hη : 0≤η) (height : ∀ Z∈O, Z.card<r) (rank : damaged⊆ordinary n r)
    (extensions : ∀ C∈D, C.card+1<r →
      ((univ.filter (fun v => v∉C ∧ insert v C∈O ∧ insert v C∉D)).card:ℝ) ≤ η*n)
    (injured : ∀ C : Finset (Fin n), C.card+1=r → (degree damaged C:ℝ) ≤ η*n)
    (C : Finset (Fin n)) :
    (degree ((pivots O D damaged).filter (fun S => S.card=C.card+1)) C:ℝ) ≤ η*n := by
  classical
  let F := (pivots O D damaged).filter (fun S => S.card=C.card+1)
  by_cases top : C.card+1=r
  · apply (Nat.cast_le.mpr (degree_mono (H:=F) (H':=damaged) ?_ C)).trans (injured C top)
    intro S hS
    obtain ⟨hp,sz⟩ := mem_filter.mp hS
    rcases mem_union.mp hp with low|ok
    · have lt := height S (mem_filter.mp low).2.1
      omega
    · exact ok
  · have low (S : Finset (Fin n)) (hs : S∈F) : minimalPivot O D S := by
      obtain ⟨mem,sz⟩ := mem_filter.mp hs
      rcases mem_union.mp mem with s|s
      · exact (mem_filter.mp s).2
      · exact (top (sz.symm.trans (mem_ordinary.mp (rank s)))).elim
    by_cases witness : ∃ S∈F, C⊆S
    · obtain ⟨S,hS,sub⟩ := witness
      have sz := (mem_filter.mp hS).2
      have proper : C⊂S := Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun he => by rw [he] at sz; omega⟩
      have localBound := extensions C ((low S hS).2.2 C proper) (sz ▸ height S (low S hS).1)
      have inside : F⊆(ordinary n (C.card+1)).filter (fun E => E∈O ∧ E∉D) := by
        intro E hE
        exact mem_filter.mpr ⟨mem_ordinary.mpr (mem_filter.mp hE).2,(low E hE).1,(low E hE).2.1⟩
      have d := degree_mono inside C
      rw [extension_degree C (fun E => E∈O ∧ E∉D)] at d
      exact (Nat.cast_le.mpr d).trans localBound
    · have empty : F.filter (C⊆·)=∅ := eq_empty_iff_forall_notMem.mpr
        (fun S hs => witness ⟨S,(mem_filter.mp hs).1,(mem_filter.mp hs).2⟩)
      change ((F.filter (C⊆·)).card:ℝ) ≤ _
      rw [empty,card_empty,Nat.cast_zero]
      positivity

/-- A rank-j sparse family with ridge degree ≤η n has at most
η n^(j-|C|) members through every smaller C. -/
theorem sparse_star (P : Finset (Finset (Fin n))) {j : ℕ} (C : Finset (Fin n))
    (rank : ∀ S∈P, S.card=j) {η : ℝ} (hη : 0≤η)
    (ridge : ∀ R : Finset (Fin n), R.card+1=j → (degree P R:ℝ)≤η*n)
    (small : C.card<j) :
    (degree P C:ℝ) ≤ η*(n:ℝ)^(j-C.card) := by
  have h := Template.occurrences_through P id C (j:=j-1) (by omega)
    (fun t ht => by rw [id_eq,rank t ht]; omega) (fun R size _ => ridge R (by omega))
  have chooseBound : (n-C.card).choose (j-1-C.card) ≤ n^(j-1-C.card) :=
    (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left (Nat.sub_le ..) _)
  have castBound : (((n-C.card).choose (j-1-C.card)):ℝ)≤(n:ℝ)^(j-1-C.card) := by exact_mod_cast chooseBound
  simp only [Fintype.card_fin,id_eq] at h
  apply h.trans ((mul_le_mul_of_nonneg_right castBound (mul_nonneg hη (Nat.cast_nonneg n))).trans_eq ?_)
  rw [show j-C.card=(j-1-C.card)+1 by omega,pow_succ]
  ring

/-- Number of chosen ordinary blocks through a small union, at one pivot. -/
theorem small_batch (A : Finset (Finset (Fin n))) {q r lam : ℕ} (rq : r≤q)
    (rank : A⊆ordinary n q) (cap : ∀ f∈ordinary n r, degree A f≤lam)
    (S Z : Finset (Fin n)) (pivot : ∀ t∈A, S⊆t) (small : (S∪Z).card≤r) :
    (degree A Z:ℝ)≤lam*(n:ℝ)^(r-(S∪Z).card) := by
  have eq : A.filter (Z⊆·) = A.filter (S∪Z⊆·) := filter_congr (fun t ht => by
    simp [union_subset_iff,pivot t ht])
  have h := Template.occurrences_through A id (S∪Z) small
    (fun t ht => rq.trans_eq (mem_ordinary.mp (rank ht)).symm)
    (b := (lam:ℝ)) (fun R sz _ => Nat.cast_le.mpr (cap R (mem_ordinary.mpr sz)))
  simp only [Fintype.card_fin,id_eq] at h
  rw [degree,eq,mul_comm]
  apply h.trans (mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _))
  exact_mod_cast (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left (Nat.sub_le n (S∪Z).card) (r-(S∪Z).card))

/-- All blocks from a batch through a large union use one common r-face. -/
theorem large_batch (A : Finset (Finset (Fin n))) {r lam : ℕ}
    (cap : ∀ f∈ordinary n r, degree A f≤lam) (S Z : Finset (Fin n))
    (pivot : ∀ t∈A, S⊆t) (large : r≤(S∪Z).card) : degree A Z≤lam := by
  obtain ⟨R,sub,sz⟩ := exists_subset_card_eq large
  apply le_trans _ (cap R (mem_ordinary.mpr sz))
  apply card_le_card
  intro t ht
  obtain ⟨tA,zt⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨tA,sub.trans (union_subset (pivot t tA) zt)⟩

/-- Count the small-union contributions from all processed pivots. The
intersection class (|S|, S ∩ Z) occurs in at most (r+1)2^|Z| ways. -/
theorem small_history (P : Finset (Finset (Fin n))) (A : Finset (Fin n)→Finset (Finset (Fin n)))
    (Z : Finset (Fin n)) {q r lam : ℕ} (rq : r≤q) {η : ℝ} (hη : 0≤η)
    (noPrior : ∀ S∈P, ¬S⊆Z) (maxRank : ∀ S∈P, S.card≤r)
    (ridge : ∀ R : Finset (Fin n), (degree (P.filter (fun S => S.card=R.card+1)) R:ℝ)≤η*n)
    (blocks : ∀ S∈P, A S⊆ordinary n q) (fixed : ∀ S∈P, ∀ t∈A S, S⊆t)
    (cap : ∀ S∈P, ∀ f∈ordinary n r, degree (A S) f≤lam) :
    (∑ S∈P.filter (fun S => (S∪Z).card≤r), (degree (A S) Z:ℝ)) ≤
      (r+1:ℕ)*((2:ℝ)^Z.card)*(lam*η)*(n:ℝ)^(r-Z.card) := by
  classical
  let small := P.filter (fun S => (S∪Z).card≤r)
  let kinds := range (r+1) ×ˢ Z.powerset
  let tag (S : Finset (Fin n)) := (S.card,S∩Z)
  have maps (S) (hS : S∈small) : tag S∈kinds := mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (maxRank S (mem_filter.mp hS).1)),mem_powerset.mpr inter_subset_right⟩
  rw [←sum_fiberwise_of_maps_to maps]
  have each (k : ℕ×Finset (Fin n)) (_ : k∈kinds) :
      (∑ S∈small.filter (fun S => tag S=k), (degree (A S) Z:ℝ)) ≤ lam*η*(n:ℝ)^(r-Z.card) := by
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
      have count := sparse_star (P.filter (fun S => S.card=k.1)) k.2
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
        exact small_batch _ rq (blocks S hs) (cap S hs) S Z (fixed S hs) sm
      apply (sum_le_sum bound).trans
      rw [sum_const,nsmul_eq_mul]
      apply (mul_le_mul_of_nonneg_right countF (by positivity)).trans_eq
      have u := card_union_add_card_inter S₀ Z
      rw [j,intersection] at u
      have power : k.1-k.2.card+(r-(S₀∪Z).card)=r-Z.card := by omega
      rw [show η*(n:ℝ)^(k.1-k.2.card)*(lam*(n:ℝ)^(r-(S₀∪Z).card)) =
          lam*η*((n:ℝ)^(k.1-k.2.card)*(n:ℝ)^(r-(S₀∪Z).card)) by ring,←pow_add,power]
    · change (∑ S∈F, (degree (A S) Z:ℝ)) ≤ _
      rw [not_nonempty_iff_eq_empty.mp existsS,sum_empty]
      positivity
  apply (sum_le_sum each).trans_eq
  simp [kinds,nsmul_eq_mul,mul_assoc]

end DesignThresholds.Precover
