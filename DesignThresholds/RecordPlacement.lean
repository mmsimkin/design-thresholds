module

public import DesignThresholds.ProjectionRecords
public import DesignThresholds.PlacementBounds

@[expose] public section

/-! Injective physical relabelling of the bounded signed ordinary filling in §4. -/
noncomputable section
namespace DesignThresholds.Template.Signed
variable {V W A : Type*} [DecidableEq V] [DecidableEq W]

/-- Pull back a set only inside the finite local universe of the record. -/
def localPreimage (U : Finset V) (f : V → W) (T : Finset W) := U.filter (fun x => f x ∈ T)

/-- Transport a signed array, extending by zero outside the embedded universe. -/
def relabel (U : Finset V) (f : V → W) (z : Weights V) : Weights W :=
  fun T => if T ⊆ U.image f then z (localPreimage U f T) else 0

omit [DecidableEq V] in
private theorem preimage_image {U B : Finset V} {f : V → W} (inj : Set.InjOn f U) (sub : B⊆U) :
    localPreimage U f (B.image f) = B := by
  ext v
  constructor
  · intro h
    obtain ⟨hu,im⟩ := Finset.mem_filter.mp h
    obtain ⟨w,hw,eq⟩ := Finset.mem_image.mp im
    exact inj (sub hw) hu eq ▸ hw
  · intro h
    exact Finset.mem_filter.mpr ⟨sub h,Finset.mem_image_of_mem f h⟩

omit [DecidableEq V] in
private theorem image_preimage {U : Finset V} {B : Finset W} {f : V → W} (sub : B⊆U.image f) :
    (localPreimage U f B).image f=B := by
  ext v
  constructor
  · intro h
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hw).2
  · intro h
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp (sub h)
    exact Finset.mem_image_of_mem f (Finset.mem_filter.mpr ⟨hw,h⟩)

omit [DecidableEq V] in
theorem relabel_image {U B : Finset V} (f : V → W) (z : Weights V) (inj : Set.InjOn f U) (sub : B⊆U) :
    relabel U f z (B.image f)=z B := by
  rw [relabel,ite_eq_left (Finset.image_subset_image sub),preimage_image inj sub]

omit [DecidableEq V] in
private theorem localSubset {U I J : Finset V} {f : V → W} (inj : Set.InjOn f U)
    (hI : I⊆U) (hJ : J⊆U) : I.image f ⊆ J.image f ↔ I⊆J := by
  refine ⟨?_,Finset.image_subset_image⟩
  intro sub x hx
  obtain ⟨y,hy,eq⟩ := Finset.mem_image.mp (sub (Finset.mem_image_of_mem f hx))
  exact inj (hJ hy) (hI hx) eq ▸ hy

omit [DecidableEq V] in
theorem powerset_relabel {U : Finset V} {f : V→W} (inj : Set.InjOn f U) (k : ℕ) :
    (U.image f).powersetCard k = (U.powersetCard k).image (Finset.image f) := by
  ext T
  constructor
  · intro ht
    obtain ⟨sub,sz⟩ := Finset.mem_powersetCard.mp ht
    have small : localPreimage U f T ⊆ U := Finset.filter_subset ..
    refine Finset.mem_image.mpr ⟨_,Finset.mem_powersetCard.mpr ⟨small,?_⟩,image_preimage sub⟩
    rw [← Finset.card_image_of_injOn (inj.mono small),image_preimage sub,sz]
  · intro ht
    obtain ⟨I,hI,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨sub,sz⟩ := Finset.mem_powersetCard.mp hI
    exact Finset.mem_powersetCard.mpr ⟨Finset.image_subset_image sub,
      (Finset.card_image_of_injOn (inj.mono sub)).trans sz⟩

omit [DecidableEq V] in
theorem localInjective {U : Finset V} {f : V→W} (inj : Set.InjOn f U) (k : ℕ) :
    Set.InjOn (Finset.image f) (U.powersetCard k) := by
  intro I hI J hJ eq
  have a := (Finset.mem_powersetCard.mp hI).1
  have b := (Finset.mem_powersetCard.mp hJ).1
  exact Finset.Subset.antisymm ((localSubset inj a b).mp eq.le) ((localSubset inj b a).mp eq.ge)

/-- Every inclusive projection commutes with the physical relabelling;
injectivity is needed only on this one record's local universe. -/
theorem project_relabel (U : Finset V) (f : V→W) (inj : Set.InjOn f U)
    (k : ℕ) (z : Weights V) (I : Finset V) (hI : I⊆U) :
    project (U.image f) k (relabel U f z) (I.image f) = project U k z I := by
  classical
  rw [project_eq_sum,project_eq_sum,powerset_relabel inj,Finset.sum_image (localInjective inj _)]
  apply Finset.sum_congr rfl
  intro T ht
  have sub := (Finset.mem_powersetCard.mp ht).1
  simp only [localSubset inj hI sub,relabel_image f z inj sub]

omit [DecidableEq V] in
theorem mass_relabel (U : Finset V) (f : V→W) (inj : Set.InjOn f U) (k : ℕ) (z : Weights V) :
    mass (U.image f) k (relabel U f z) = mass U k z := by
  classical
  unfold mass
  rw [powerset_relabel inj,Finset.sum_image (localInjective inj _)]
  exact Finset.sum_congr rfl fun T ht => congrArg Int.natAbs
    (relabel_image f z inj (Finset.mem_powersetCard.mp ht).1)

private theorem fixed_image {O : Finset V} {f : V→V} (fixes : ∀ o∈O, f o=o) {T : Finset V} (sub : T⊆O) :
    T.image f=T := by
  simpa using (Finset.image_congr (g := id) fun x hx => fixes x (sub hx))

/-- The rows of the target array live on the fixed physical old set. Every
allowed local relabelling therefore yields a filling of that very same array,
including all old-support witnesses. -/
theorem OldFilling.relabel {O W₀ : Finset V} {a b : ℕ} {x z : Weights V}
    (filled : OldFilling O W₀ a b x z) (f : V→V) (inj : Set.InjOn f (↑(O∪W₀ : Finset V) : Set V))
    (fixes : ∀ o∈O, f o=o) :
    OldFilling O (W₀.image f) a b x (Signed.relabel (O∪W₀) f z) := by
  classical
  let U := O∪W₀
  have old : O⊆U := Finset.subset_union_left
  have imageO : O.image f=O := fixed_image fixes (Finset.Subset.refl _)
  have eq : U.image f = O∪W₀.image f := by simp only [U,Finset.image_union,imageO]
  constructor
  · intro T ht
    rw [←eq] at ht ⊢
    obtain ⟨I,hi,rfl⟩ := Finset.mem_image.mp (powerset_relabel inj b ▸ ht)
    have sub := (Finset.mem_powersetCard.mp hi).1
    rw [project_relabel _ _ inj _ _ _ sub,filled.1 I hi]
    by_cases within : I⊆O
    · rw [fixed_image fixes within]
    · have out : ¬ I.image f⊆O := fun h => within ((localSubset inj sub old).mp (by rwa [imageO]))
      simp [extend,within,out]
  · intro T ht nz
    rw [← eq] at ht
    obtain ⟨I,hi,rfl⟩ := Finset.mem_image.mp (powerset_relabel inj a ▸ ht)
    have sub := (Finset.mem_powersetCard.mp hi).1
    rw [relabel_image f z inj sub] at nz
    obtain ⟨S,hs,nonzero,olds⟩ := filled.2 I hi nz
    refine ⟨S,hs,nonzero,?_⟩
    intro v hv
    obtain ⟨im,ov⟩ := Finset.mem_inter.mp hv
    obtain ⟨i,mem,hv⟩ := Finset.mem_image.mp im
    have same : i=v := inj (sub mem) (old ov) (hv.trans (fixes v ov).symm)
    exact olds (Finset.mem_inter.mpr ⟨same ▸ mem,ov⟩)

/-- The old and privately named parts of a single support face in the format
taken by the physical placement theorem. -/
def namedSupport (O W₀ B : Finset V) : Replacement.NamedSet (↥W₀) V :=
  (B∩O,Finset.univ.filter (fun i : ↥W₀ => i.val∈B))

/-- Reassign every private label of one pattern, fixing its other labels. -/
def relocate (W₀ : Finset V) (σ : ↥W₀→V) (x : V) : V :=
  if h : x ∈ W₀ then σ ⟨x,h⟩ else x

theorem relocate_old {O W₀ : Finset V} (separate : Disjoint O W₀) (σ : ↥W₀→V) :
    ∀ o∈O, relocate W₀ σ o=o := fun _ ho =>
  dite_eq_right (fun hw => Finset.disjoint_left.mp separate ho hw)

theorem relocate_inj {O W₀ : Finset V} (σ : ↥W₀→V) (inj : Function.Injective σ)
    (off : ∀ i, σ i∉O) :
    Set.InjOn (relocate W₀ σ) (↑(O∪W₀ : Finset V) : Set V) := by
  intro x hx y hy eq
  by_cases a : x∈W₀ <;> by_cases b : y∈W₀
  · exact congrArg Subtype.val (inj (by simpa only [relocate,dite_eq_left a,dite_eq_left b] using eq))
  · have old := (Finset.mem_union.mp hy).resolve_right b
    rw [relocate,dite_eq_left a,relocate,dite_eq_right b] at eq
    exact (off ⟨x,a⟩ (eq ▸ old)).elim
  · have old := (Finset.mem_union.mp hx).resolve_right a
    rw [relocate,dite_eq_right a,relocate,dite_eq_left b] at eq
    exact (off ⟨y,b⟩ (eq ▸ old)).elim
  · simpa only [relocate,dite_eq_right a,dite_eq_right b] using eq

theorem realize_namedSupport {O W₀ B : Finset V} (sep : Disjoint O W₀) (σ : ↥W₀→V) (sub : B⊆O∪W₀) :
    Replacement.realize σ (namedSupport O W₀ B) = B.image (relocate W₀ σ) := by
  classical
  ext x
  constructor
  · intro h
    rcases Finset.mem_union.mp h with o|v
    · obtain ⟨bx,old⟩ := Finset.mem_inter.mp o
      exact Finset.mem_image.mpr ⟨x,bx,relocate_old sep σ x old⟩
    · obtain ⟨⟨i,hi⟩,hb,rfl⟩ := Finset.mem_image.mp v
      exact Finset.mem_image.mpr ⟨i,(Finset.mem_filter.mp hb).2,by simp [relocate,hi]⟩
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    by_cases w : i∈W₀
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨⟨i,w⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,by simp [relocate,w]⟩
    · exact Finset.mem_union_left _ (by simpa only [namedSupport,relocate,dite_eq_right w] using
        (Finset.mem_inter.mpr ⟨hi,(Finset.mem_union.mp (sub hi)).resolve_right w⟩))
/-- Turn the injective assignment supplied by physical placement directly
into a new signed record. The previously placed arrays P are kept fixed.
Each resulting nonzero physical face is precisely the realization of a
nonzero named face of the original bounded pattern with its same coefficient. -/
theorem placed_record_exact [DecidableEq A] (U O W₀ : Finset V) (S : Finset A) (P : Finset A→Weights V)
    {k : ℕ} (size : S.card=k+1) (sep : Disjoint O W₀) (old : O⊆U)
    (σ : ↥W₀→V) (inj : Function.Injective σ) (off : ∀ i, σ i∉O) (inside : ∀ i, σ i∈U)
    (prior : ∀ I⊆U, I.card<k → ∀ T∈S.powersetCard k, project U k (P T) I=subfaceSum P T I.card I)
    (olds : ∀ I∈U.powersetCard k, subfaceSum P S k I≠0 → I⊆O)
    (z : Weights V) (filled : OldFilling O W₀ (k+1) k (subfaceSum P S k) z) :
    ∃ v : Weights V, v = trim (O∪W₀.image (relocate W₀ σ)) (k+1)
      (relabel (O∪W₀) (relocate W₀ σ) z) ∧ (∀ I⊆U, I.card<k+1 → project U (k+1) v I=subfaceSum P S I.card I) ∧
      mass U (k+1) v=mass (O∪W₀) (k+1) z ∧
      ∀ B, v B≠0 → B.card=k+1 ∧ (B∩Finset.univ.image σ).Nonempty ∧
        (∃ T∈S.powersetCard k, ∃ I∈O.powersetCard k, P T I≠0 ∧ B \ Finset.univ.image σ ⊆ I) ∧
        ∃ b∈(O∪W₀).powersetCard (k+1), z b=v B ∧ B=Replacement.realize σ (namedSupport O W₀ b) := by
  classical
  let f := relocate W₀ σ
  let D := O∪W₀
  have one : Set.InjOn f D := relocate_inj σ inj off
  have fO : O.image f=O := fixed_image (relocate_old sep σ) (Finset.Subset.refl _)
  have fW : W₀.image f=Finset.univ.image σ := by
    ext v
    simp only [Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,wi,rfl⟩
      exact ⟨⟨i,wi⟩,by simp [f,relocate,wi]⟩
    · rintro ⟨⟨i,wi⟩,rfl⟩
      exact ⟨i,wi,by simp [f,relocate,wi]⟩
  have fD : D.image f=O∪W₀.image f := by simp only [D,Finset.image_union,fO]
  have domain : O∪W₀.image f ⊆ U := Finset.union_subset old (by
    rw [fW]
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    exact inside i)
  let moved := relabel D f z
  let v := trim (O∪W₀.image f) (k+1) moved
  have physical := filled.relabel f one (relocate_old sep σ)
  obtain ⟨proj,massEq,support⟩ := record_of_filling U O (W₀.image f) S P size domain prior olds moved physical
  have unchanged := mass_relabel D f one (k+1) z
  rw [fD] at unchanged
  refine ⟨v,rfl,proj,massEq.trans unchanged,?_⟩
  intro B nz
  obtain ⟨sz,sub,meets,owner⟩ := support B nz
  rw [fW] at meets owner
  refine ⟨sz,meets,owner,?_⟩
  have rankB : B∈(D.image f).powersetCard (k+1) := Finset.mem_powersetCard.mpr ⟨fD ▸ sub,sz⟩
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp (powerset_relabel one _ ▸ rankB)
  have valid : b.image f∈(O∪W₀.image f).powersetCard (k+1) := fD ▸ rankB
  have small := (Finset.mem_powersetCard.mp hb).1
  exact ⟨b,hb,by simp only [v,trim,ite_eq_left valid,moved,relabel_image f z one small],
    (realize_namedSupport sep σ small).symm⟩

/-- A relocated filling serving the unchanged lower-level records. -/
theorem placed_record [DecidableEq A] (U O W₀ : Finset V) (S : Finset A) (P : Finset A→Weights V)
    {k : ℕ} (size : S.card=k+1) (sep : Disjoint O W₀) (old : O⊆U)
    (σ : ↥W₀→V) (inj : Function.Injective σ) (off : ∀ i, σ i∉O) (inside : ∀ i, σ i∈U)
    (prior : ∀ I⊆U, I.card<k → ∀ T∈S.powersetCard k, project U k (P T) I=subfaceSum P T I.card I)
    (olds : ∀ I∈U.powersetCard k, subfaceSum P S k I≠0 → I⊆O)
    (z : Weights V) (filled : OldFilling O W₀ (k+1) k (subfaceSum P S k) z) :
    ∃ v : Weights V, (∀ I⊆U, I.card<k+1 → project U (k+1) v I=subfaceSum P S I.card I) ∧
      mass U (k+1) v=mass (O∪W₀) (k+1) z ∧
      ∀ B, v B≠0 → B.card=k+1 ∧ (B∩Finset.univ.image σ).Nonempty ∧
        (∃ T∈S.powersetCard k, ∃ I∈O.powersetCard k, P T I≠0 ∧ B \ Finset.univ.image σ ⊆ I) ∧
        ∃ b∈(O∪W₀).powersetCard (k+1), z b=v B ∧ B=Replacement.realize σ (namedSupport O W₀ b) := by
  obtain ⟨v,_,spec⟩ := placed_record_exact U O W₀ S P size sep old σ inj off inside prior olds z filled
  exact ⟨v,spec⟩

/-- The finite placement pattern contains exactly the nonzero support rows.
Absolute coefficient multiplicity is accounted for by the signed mass. -/
def supportPattern (O W₀ : Finset V) (k : ℕ) (z : Weights V) : Finset (Replacement.NamedSet (↥W₀) V) :=
  (((O∪W₀).powersetCard k).filter (z · ≠ 0)).image (namedSupport O W₀)

theorem supportPattern_card (O W₀ : Finset V) (k : ℕ) (z : Weights V) :
    (supportPattern O W₀ k z).card ≤ mass (O∪W₀) k z := by
  apply Finset.card_image_le.trans
  rw [Finset.card_eq_sum_ones]
  apply le_trans (Finset.sum_le_sum (g := fun B => (z B).natAbs) ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (by intros; exact Nat.zero_le _))
  exact fun B hB => Int.natAbs_pos.mpr (Finset.mem_filter.mp hB).2

private theorem named_arity {O W₀ B : Finset V} (sep : Disjoint O W₀) (sub : B⊆O∪W₀) :
    Replacement.arity (namedSupport O W₀ B)=B.card := by
  classical
  let t := namedSupport O W₀ B
  have same : relocate W₀ Subtype.val = id := by
    funext v
    by_cases h : v∈W₀ <;> simp [relocate,h]
  have eq : Replacement.realize Subtype.val t = B := by
    simpa only [same,Finset.image_id] using realize_namedSupport sep Subtype.val sub
  have dis : Disjoint t.1 (t.2.image Subtype.val) := by
    apply Finset.disjoint_left.mpr
    intro v ho hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    exact Finset.disjoint_left.mp sep (Finset.mem_inter.mp ho).2 i.property
  conv_rhs => rw [← eq,Replacement.realize,Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ Subtype.val_injective]
  rfl

/-- A lower-rank replacement at one ordinary site, with a fresh choice of
all labels. Its actual signed support satisfies every physical goodness and
saturation test. The input consists of the bounded old-respecting filling,
the ordinary good-extension bound, and the load of the retained occurrences. -/
theorem place_lower_record [DecidableEq A] {E : Type*}
    (U O W₀ : Finset V) (S : Finset A) (P : Finset A→Weights V) (k : ℕ) (size : S.card=k+1)
    (sep : Disjoint O W₀) (old : O⊆U)
    (prior : ∀ I⊆U, I.card<k → ∀ T∈S.powersetCard k, project U k (P T) I=subfaceSum P T I.card I)
    (olds : ∀ I∈U.powersetCard k, subfaceSum P S k I≠0 → I⊆O)
    (z : Weights V) (filled : OldFilling O W₀ (k+1) k (subfaceSum P S k) z)
    (good : Finset V→Prop) [DecidablePred good] (face : E→Finset V) (kept : Finset E)
    {Q labels width n₀ : ℕ} {B : ℕ→ℝ} {δ δ₀ ε₀ M K : ℝ}
    (cal : Replacement.PlacementCalibration (k+1) Q labels width M K B δ₀ ε₀ n₀)
    (hn : n₀≤U.card) (hδ : δ≤δ₀) (hK : 0≤K) (labelCap : O.card+W₀.card≤labels)
    (termCap : mass (O∪W₀) (k+1) z * 2^(k+1) ≤ Q)
    (rank : ∀ e∈kept, (face e).card=k+1)
    (load : ∀ C⊆U, C.card≤k+1 →
      ((Replacement.through face kept C).card:ℝ)≤B C.card*(U.card:ℝ)^(k+1-C.card))
    (missing : ∀ C⊆U, C.card<k+1 → good C →
      ((U.filter (fun x => x∉C ∧ ¬good (insert x C))).card:ℝ) ≤ δ*U.card)
    (oldGood : ∀ I∈O.powersetCard k, subfaceSum P S k I≠0 → ∀ J⊆I, good J) :
    ∃ v : Weights V, ∃ fresh : Finset V,
      (∀ I⊆U, I.card<k+1 → project U (k+1) v I=subfaceSum P S I.card I) ∧
      mass U (k+1) v=mass (O∪W₀) (k+1) z ∧ Disjoint O fresh ∧ fresh⊆U ∧ fresh.card=W₀.card ∧
      ∀ B', v B'≠0 → B'.card=k+1 ∧ (B'∩fresh).Nonempty ∧
        (∃ T∈S.powersetCard k, ∃ I∈O.powersetCard k, P T I≠0 ∧ B' \ fresh ⊆ I) ∧
        ∀ C⊆B', good C ∧ (¬C⊆O → ((Replacement.through face kept C).card:ℝ) <
          B C.card*(U.card:ℝ)^(k+1-C.card)/2) := by
  classical
  let F := supportPattern O W₀ (k+1) z
  have rows (t) (ht : t∈F) : ∃ b∈(O∪W₀).powersetCard (k+1), z b≠0 ∧ namedSupport O W₀ b=t := by
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨b,(Finset.mem_filter.mp hb).1,(Finset.mem_filter.mp hb).2,rfl⟩
  have oldRank (t) (ht : t∈F) : ∃ I∈O.powersetCard k, subfaceSum P S k I≠0 ∧ t.1⊆I := by
    obtain ⟨b,hb,nz,rfl⟩ := rows t ht
    exact filled.2 b hb nz
  have children := Replacement.place_bounded F O U (fun _ => U) face kept ∅ good
    (η := 1) (ε := 0) cal (by omega) (le_refl _) hn (by norm_num) hδ hK
    (by simpa using labelCap)
    ((Nat.mul_le_mul_right _ (supportPattern_card O W₀ _ z)).trans termCap)
    (fun _ => rfl) (fun _ => Finset.Subset.refl _) rank
    (fun C ci sz => by simpa using load C ci sz)
    (fun _ C cs cg gd _ => by
      convert missing C cs cg gd using 2
      congr 1
      ext x
      simp) (fun lt => (Nat.lt_irrefl _ lt).elim)
    old (fun t ht => by obtain ⟨b,_,_,rfl⟩ := rows t ht; exact Finset.inter_subset_right)
    (fun t ht => by obtain ⟨b,hb,_,rfl⟩ := rows t ht; obtain ⟨sub,sz⟩ := Finset.mem_powersetCard.mp hb
                    exact (named_arity sep sub).trans sz)
    (fun t ht => by obtain ⟨I,hI,_,sub⟩ := oldRank t ht
                    exact (Finset.card_le_card sub).trans ((Finset.mem_powersetCard.mp hI).2.le.trans (by omega)))
    (fun t ht C hc => by obtain ⟨I,hI,nonzero,sub⟩ := oldRank t ht
                         exact oldGood I hI nonzero C (hc.trans sub))
    (fun _ _ _ _ => Or.inl rfl)
  obtain ⟨σ,inside,inj,off,_,test⟩ := children
  obtain ⟨v,proj,weight,support⟩ := placed_record U O W₀ S P size sep old σ inj off inside prior olds z filled
  refine ⟨v,Finset.univ.image σ,proj,weight,?_,?_,by simp [Finset.card_image_of_injective _ inj],?_⟩
  · apply Finset.disjoint_left.mpr
    intro x xo hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact off i xo
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact inside i
  · intro R nz
    obtain ⟨sz,fresh,owner,b,hb,value,eq⟩ := support R nz
    refine ⟨sz,fresh,owner,?_⟩
    intro C sub
    have mem : namedSupport O W₀ b∈F := Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
      ⟨hb,fun zero => nz (value ▸ zero)⟩)
    have checks := (test _ mem C (eq ▸ sub)).1 ((Finset.card_le_card sub).trans_eq sz)
    exact ⟨checks.1,fun no => by simpa using checks.2 (fun inc => no (inc.trans Finset.inter_subset_right))⟩

end DesignThresholds.Template.Signed
