module

public import DesignThresholds.PivotClean

@[expose] public section

/-! The good complex of a lower-rank ordinary pivot link. -/
noncomputable section
open scoped Classical
namespace DesignThresholds.Precover
open Finset
variable {n r : ℕ}

/-- Ordinary link good sets, before searching the next batch. -/
def linkGood (O : Set (Finset (Fin n))) (r : ℕ) (past : Finset (Finset (Fin n)))
    (S : Finset (Fin n)) : Set (Finset (Fin (n-S.card))) :=
  {I | I.card<r-S.card ∧ Clean O r past (lift S I)}

theorem lift_insert (S : Finset (Fin n)) (I : Finset (Fin (n-S.card))) (v : Fin (n-S.card)) :
    lift S (insert v I)=insert (label S v) (lift S I) := by
  ext x
  simp [lift,or_left_comm]

private theorem lift_new (S : Finset (Fin n)) {I : Finset (Fin (n-S.card))} {v} (outside : v∉I) :
    label S v∉lift S I := by
  intro mem
  exact outside ((mem_map' _).mp ((mem_union.mp mem).resolve_left (label_not_mem S v)))

/-- Estimates for all hypotheses of the lower rank instance at an actual
pivot. Only the physical forbidden-degree estimate is needed separately. -/
theorem clean_link_instance {q lam : ℕ} {O : Set (Finset (Fin n))}
    {past : Finset (Finset (Fin n))} (S : Finset (Fin n)) (rs : S.card<r)
    (current : Clean O r past S) (m : Finset (Fin n)→ℕ)
    (bounded : ∀ e, m e≤lam)
    (support : ∀ E, S⊆E → m E≠0 → E.card=r ∧ Clean O r past E)
    {b p d ζ : ℝ} (hb : 0≤b) (hp : 0≤p) (hd : 0≤d)
    (missing : ∀ C∈O, C.card+1<r → ((Robust.missing O (ordinary n) C univ).card:ℝ)≤b)
    (ridge : ∀ C : Finset (Fin n), (degree (past.filter (fun T => T.card=C.card+1)) C:ℝ)≤p)
    (defects : ∀ R : Finset (Fin n), R.card+1=r → Clean O r past R →
      (degree (Robust.defects O (ordinary n r) m lam) R:ℝ)≤d)
    (tolerance : 2^r*(b+p)+d ≤ ζ*(n-S.card:ℕ))
    (B : Finset (Finset (Fin (n-S.card))))
    (forbidden : B⊆ordinary (n-S.card) (q-S.card))
    (forbDegree : ∀ e∈ordinary (n-S.card) (r-S.card),
      (degree B e:ℝ)≤ζ*(n-S.card:ℕ)^(q-S.card-(r-S.card))) :
    Robust.Instance (ordinary (n-S.card)) {univ} (q-S.card) (r-S.card) lam (n-S.card) ζ
      (linkGood O r past S) (fun e => m (lift S e)) B := by
  classical
  let bad (R : Finset (Fin n)) := (univ \ R).filter (fun v => ¬ Clean O r past (insert v R))
  have cleanCost (R : Finset (Fin n)) (sz : R.card<r) (ok : Clean O r past R) :
      ((bad R).card:ℝ) ≤ 2^r*(b+p) :=
    (unclean_extensions ok sz hb missing ridge).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) sz.le) (add_nonneg hb hp))
  have tol : 0≤ζ*(n-S.card:ℕ) := le_trans (by positivity) tolerance
  refine ⟨⟨by simpa using Nat.sub_pos_of_lt rs,by simpa [lift] using current⟩,
    fun I hI => ⟨hI.1,mem_ordinary.mpr rfl⟩,
    fun I hI T hT => ⟨(card_le_card hT).trans_lt hI.1,hI.2.down (lift_subset_lift.mpr hT)⟩,
    ?_,fun e => bounded _,?_,?_,forbidden,forbDegree⟩
  · intro I ok low L cls
    obtain rfl := mem_singleton.mp cls
    let R := lift S I
    have rank : R.card<r := by dsimp [R]; rw [lift_card]; omega
    apply le_trans _ ((cleanCost R rank ok.2).trans ((le_add_of_nonneg_right hd).trans tolerance))
    apply Nat.cast_le.mpr (card_le_card_of_injOn (label S) ?_ (label S).injective.injOn)
    intro v hv
    have hv' : v ∈ Robust.missing (linkGood O r past S) (ordinary (n-S.card)) I univ := hv
    obtain ⟨_,vNew,_,fails⟩ := mem_filter.mp hv'
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,lift_new S vNew⟩,?_⟩
    intro physical
    apply fails
    refine ⟨(card_insert_of_notMem vNew).trans_lt low,?_⟩
    rwa [lift_insert]
  · intro e pos
    obtain ⟨rank,good⟩ := support _ (base_subset S e) pos
    rw [lift_card] at rank
    refine ⟨mem_ordinary.mpr (by omega),fun T hT => ⟨?_,good.down (lift_subset_lift.mpr hT.subset)⟩⟩
    have strict := card_lt_card hT
    omega
  · intro I hI
    let R := lift S I
    have rl := mem_ordinary.mp hI
    have sr : R.card+1=r := by dsimp [R]; rw [lift_card]; omega
    let goodD := Robust.defects O (ordinary n r) m lam
    let rows := (Robust.defects (linkGood O r past S) (ordinary (n-S.card) (r-S.card))
      (fun e => m (lift S e)) lam).filter (I⊆·)
    change (rows.card:ℝ) ≤ _
    by_cases hn : rows.Nonempty
    · have spec (e) (he : e∈rows) : e.card=r-S.card ∧ I⊂e ∧
          Robust.GoodFace (linkGood O r past S) e ∧ m (lift S e)≠lam := by
        obtain ⟨defect,through⟩ := mem_filter.mp he
        obtain ⟨face,good,wrong⟩ := mem_filter.mp defect
        have sz := mem_ordinary.mp face
        exact ⟨sz,Finset.ssubset_iff_subset_ne.mpr ⟨through,fun eq => by rw [eq] at rl; omega⟩,good,wrong⟩
      obtain ⟨e,eg⟩ := hn
      have cleanR := ((spec e eg).2.2.1 I (spec e eg).2.1).2
      let dirty := (ordinary n r).filter (fun E => ¬Clean O r past E)
      have charge : rows.map (liftEmbedding S) ⊆ (dirty.filter (R⊆·)) ∪ (goodD.filter (R⊆·)) := by
        intro E he
        obtain ⟨e,hr,rfl⟩ := mem_map.mp he
        obtain ⟨sz,inc,_,wrong⟩ := spec e hr
        have rank : (lift S e).card=r := by rw [lift_card,sz]; omega
        have inside := (lift_subset_lift (S:=S)).mpr inc.subset
        by_cases cleanE : Clean O r past (lift S e)
        · refine mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_ordinary.mpr rank,?_,wrong⟩,inside⟩)
          intro T ht
          exact cleanE.1 T ht.subset ((card_lt_card ht).trans_eq rank)
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_ordinary.mpr rank,cleanE⟩,inside⟩)
      have dirtyEq : (dirty.filter (R⊆·)).card=(bad R).card := by
        change degree ((ordinary n r).filter _) R=_
        have ext := extension_degree R (fun E => ¬Clean O r past E)
        rw [sr] at ext
        rw [ext]
        congr 1
        ext v
        simp [bad]
      have t := (card_le_card charge).trans (card_union_le ..)
      rw [card_map,dirtyEq] at t
      apply le_trans _ tolerance
      apply (Nat.cast_le (α:=ℝ).mpr t).trans
      rw [Nat.cast_add]
      exact add_le_add (cleanCost R (by omega) cleanR) (defects R sr cleanR)
    · simpa [not_nonempty_iff_eq_empty.mp hn] using tol

end DesignThresholds.Precover
