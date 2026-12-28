module

public import DesignThresholds.GreedyPlacement
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Uniform finite constants and application of the §4 placement observation. -/
noncomputable section
namespace DesignThresholds.Replacement
attribute [local instance] Classical.propDecidable

/-- Constants depend only on pattern size, rank and the charge per old source.
In particular the load ceilings are fixed before the goodness and full-face
error tolerances and before the ambient size. -/
structure PlacementCalibration (k Q labels width : ℕ) (M A : ℝ) (B : ℕ → ℝ)
    (δ₀ ε₀ : ℝ) (n₀ : ℕ) : Prop where
  good_pos : 0 < δ₀
  full_pos : 0 < ε₀
  positive : ∀ j, 0 < B j
  covers : ∀ j, 2*(M+width) ≤ B j
  grows : ∀ j, 2*(k:ℝ)*B j ≤ δ₀*B (j+1)
  full : ∀ j ≤ k, (A+B j)*ε₀ ≤ δ₀
  large : ∀ n : ℕ, n₀ ≤ n → 0 < n ∧ (labels:ℝ)+Q*(2*δ₀*n) < n

theorem choose_placement_constants (k Q labels width : ℕ) (M A : ℝ) (hM : 0 ≤ M) (hA : 0 ≤ A) :
    ∃ B : ℕ → ℝ, ∃ δ₀ > 0, ∃ ε₀ > 0, ∃ n₀, PlacementCalibration k Q labels width M A B δ₀ ε₀ n₀ := by
  let δ : ℝ := 1/(8*((Q:ℝ)+1))
  have hd : 0 < δ := by dsimp [δ]; positivity
  let R : ℝ := 1+2*k/δ
  have hR : 1 ≤ R := by dsimp [R]; exact le_add_of_nonneg_right (by positivity)
  let base : ℝ := 2*(M+width)+1
  have hb : 0 < base := by dsimp [base]; positivity
  let B := fun j : ℕ => base*R^j
  have hB (j : ℕ) : 0 < B j := mul_pos hb (pow_pos (by linarith : 0 < R) _)
  let ε : ℝ := δ/(A+B k+1)
  have denom : 0 < A+B k+1 := by linarith [hB k]
  have he : 0 < ε := div_pos hd denom
  refine ⟨B,δ,hd,ε,he,4*(labels+1),⟨hd,he,hB,?_,?_,?_,?_⟩⟩
  · intro j
    exact (show 2*(M+width) ≤ base by dsimp [base]; linarith).trans
      (le_mul_of_one_le_right hb.le (one_le_pow₀ hR))
  · intro j
    change 2*(k:ℝ)*(base*R^j) ≤ δ*(base*R^(j+1))
    rw [pow_succ]
    have ident : δ*R = δ+2*k := by dsimp [R]; field_simp
    have bound : 2*(k:ℝ) ≤ δ*R := by rw [ident]; linarith
    calc
      _ ≤ (δ*R)*(base*R^j) := mul_le_mul_of_nonneg_right bound (hB j).le
      _ = _ := by ring
  · intro j hj
    have mono : B j ≤ B k := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hj) hb.le
    calc
      _ ≤ (A+B k+1)*ε := mul_le_mul_of_nonneg_right (by linarith) he.le
      _ = δ := by dsimp [ε]; field_simp
  · intro n hn
    have pos : 0 < n := by omega
    have big : 4*((labels:ℝ)+1) ≤ n := by exact_mod_cast hn
    have frac : (Q:ℝ)*(2*δ) ≤ 1/4 := by
      dsimp [δ]
      have posQ : 0 < (Q:ℝ)+1 := by positivity
      field_simp
      linarith
    rw [← mul_assoc]
    constructor
    · exact pos
    · linarith only [big,mul_le_mul_of_nonneg_right frac (Nat.cast_nonneg n)]

/-- The degree budgets may be chosen before the extra ridge load of previously
placed absorbers. Only the allowable full-face tolerance is reduced. -/
theorem PlacementCalibration.extra_forbidden {k Q labels width n₀ : ℕ} {M δ₀ ε₀ : ℝ} {B : ℕ→ℝ}
    (cal : PlacementCalibration k Q labels width M 0 B δ₀ ε₀ n₀) (A : ℝ) (hA : 0≤A) :
    ∃ ε₁ : ℝ, 0<ε₁ ∧ PlacementCalibration k Q labels width M A B δ₀ ε₁ n₀ := by
  let ε₁ := min (ε₀/2) (δ₀/(2*(A+1)))
  have denom : 0<2*(A+1) := by linarith
  have small : 0<ε₁ := lt_min (half_pos cal.full_pos) (div_pos cal.good_pos denom)
  refine ⟨ε₁,small,⟨cal.good_pos,small,cal.positive,cal.covers,cal.grows,?_,cal.large⟩⟩
  intro j hj
  have old := mul_le_mul_of_nonneg_left (show ε₁≤ε₀/2 from min_le_left ..) (cal.positive j).le
  have extra := (le_div_iff₀ denom).mp (show ε₁≤δ₀/(2*(A+1)) from min_le_right ..)
  have cap := cal.full j hj
  nlinarith only [old,extra,cap,small]

variable {P V E : Type*} [DecidableEq P] [DecidableEq V]

/-- Uniform physical placement for the ordinary and partite cases. At the top
rank the scale η equals ε and the forbidden ridge degree is bounded by
(δ + A ε)n. At lower ranks no full-face input is required. -/
theorem place_bounded [Fintype P] (F : Finset (NamedSet P V)) (old ambient : Finset V)
    (alphabet : P → Finset V) (face : E → Finset V) (W : Finset E)
    (forbidden : Finset (Finset V)) (good : Finset V → Prop)
    {k g n Q labels width n₀ : ℕ} {B : ℕ → ℝ} {η δ ε δ₀ ε₀ M A : ℝ}
    (cal : PlacementCalibration k Q labels width M A B δ₀ ε₀ n₀)
    (lev : k≤g+1) (gk : g≤k) (hn : n₀≤n) (hη : 0<η) (hδ : δ≤δ₀) (hA : 0≤A)
    (label_bound : old.card+Fintype.card P≤labels) (pattern_bound : F.card*2^k≤Q)
    (asize : ∀ i, (alphabet i).card=n) (inside : ∀ i, alphabet i ⊆ ambient)
    (rank : ∀ e∈W, (face e).card=k)
    (load : ∀ C⊆ambient, C.card≤g → ((through face W C).card:ℝ) ≤ B C.card*η*(n:ℝ)^(k-C.card))
    (missing : ∀ i C, C⊆ambient → C.card<g → good C → alphabet i=ambient ∨ Disjoint (alphabet i) C →
      (((alphabet i).filter fun x => x∉C ∧ ¬good (insert x C)).card:ℝ) ≤ δ*n)
    (full : g<k → η=ε ∧ ε≤ε₀ ∧ ∀ C⊆ambient, C.card=g → good C →
      ((forbidden.filter (C⊆·)).card:ℝ) ≤ (δ+A*ε)*n)
    (old_in : old ⊆ ambient) (old_sub : ∀ b∈F, b.1⊆old) (uniform : ∀ b∈F, arity b=k)
    (old_size : ∀ b∈F, b.1.card≤g) (old_good : ∀ b∈F, ∀ C⊆b.1, good C)
    (compat : Compatible ambient alphabet F) :
    ∃ f : P→V, (∀ i, f i∈alphabet i) ∧ Function.Injective f ∧ (∀ i, f i∉old) ∧
      Set.InjOn (realize f) F ∧ ∀ b∈F, ∀ S⊆realize f b,
      (S.card≤g → good S ∧ (¬S⊆b.1 →
        ((through face W S).card:ℝ) < B S.card*η*(n:ℝ)^(k-S.card)/2)) ∧
      (g<S.card → S∉forbidden ∧ S∉W.image face) := by
  classical
  obtain ⟨pos,large⟩ := cal.large n hn
  have dn := cal.good_pos
  have ctrl : PlacementControls ambient alphabet face W forbidden good k g n η (2*δ₀) B := by
    refine ⟨pos,hη,by positivity,lev,asize,inside,rank,fun j _ => cal.positive j,load,
      ⟨δ,δ₀,by linarith,missing,fun j _ => cal.grows j⟩,?_⟩
    intro top C cs sc gd
    obtain ⟨eq,small,deg⟩ := full top
    rw [eq]
    have cost : (A+B g)*ε ≤ δ₀ := (mul_le_mul_of_nonneg_left small (add_nonneg hA (cal.positive g).le)).trans (cal.full g gk)
    calc
      _ ≤ (δ+A*ε)*n+B g*ε*n := add_le_add (deg C cs sc gd) (le_refl _)
      _ = (δ+(A+B g)*ε)*n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have hq := (subfaces_card_le F k uniform).trans pattern_bound
  have hl : (old.card:ℝ)+Fintype.card P ≤ labels := by exact_mod_cast label_bound
  have room := (add_le_add hl (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).mpr hq)
    (show 0≤2*δ₀*(n:ℝ) by positivity))).trans_lt large
  obtain ⟨f,mem,inj,off,tests⟩ := greedy_placement F old ambient alphabet face W forbidden good k g n η
    (2*δ₀) B ctrl old_in old_sub uniform old_size old_good compat room
  exact ⟨f,mem,inj,off,realize_injOn F old f old_sub inj off,
    physical_checks F old f good face W forbidden _ g old_sub inj off tests⟩

variable {U J : Type*} [DecidableEq E] [DecidableEq U]

/-- Discarded records are removed before a new placement. The retained degree
hypothesis of `place_bounded` follows from the earlier checked prefix and the
current old-parent incidence bound. The scale premise holds at lower rank with
η=1 and at top rank as soon as ε n≥1. -/
theorem loads_before_placement [Fintype J] (D : IncidenceMap E U J V)
    (ambient : Finset V) {k g n Q labels width n₀ : ℕ} {B : ℕ → ℝ} {η δ₀ ε₀ M A : ℝ}
    (cal : PlacementCalibration k Q labels width M A B δ₀ ε₀ n₀)
    {parents : Finset U} {W : Finset E} (discarded : Finset E) (dropped : Finset U)
    (before : Prefix D {S | S⊆ambient ∧ S.card≤g} (fun S => B S.card*η*(n:ℝ)^(k-S.card)/2)
      width parents W) (hn : n₀≤n) (hη : 0≤η)
    (scale : 1≤η ∨ (g<k ∧ 1≤η*n))
    (source : ∀ S⊆ambient, S.card≤g →
      (through D.parentFace parents S).card*(Fintype.card J:ℝ) ≤ M*η*(n:ℝ)^(k-S.card)) :
    ∀ C⊆ambient, C.card≤g →
      ((through D.face (retained D W discarded dropped) C).card:ℝ) ≤ B C.card*η*(n:ℝ)^(k-C.card) := by
  classical
  have npos : 1≤(n:ℝ) := by exact_mod_cast (cal.large n hn).1
  let budget := fun S : Finset V => B S.card*η*(n:ℝ)^(k-S.card)
  have all := half_budget D budget before (by
    intro S _
    change 0 ≤ B S.card*η*(n:ℝ)^(k-S.card)
    exact mul_nonneg (mul_nonneg (cal.positive _).le hη) (pow_nonneg (Nat.cast_nonneg _) _)) (by
    rintro S ⟨sub,sg⟩
    let s := η*(n:ℝ)^(k-S.card)
    have one : 1≤s := by
      rcases scale with fixed|⟨top,large⟩
      · exact one_le_mul_of_one_le_of_one_le fixed (one_le_pow₀ npos)
      · exact large.trans (mul_le_mul_of_nonneg_left (by
          rw [← pow_one (n:ℝ)]
          conv_rhs => rw [pow_one]
          exact pow_le_pow_right₀ npos (by omega)) hη)
    have src : (through D.parentFace parents S).card*(Fintype.card J:ℝ) ≤ M*s := by
      simpa only [s,mul_assoc] using source S sub sg
    have step : (width:ℝ) ≤ width*s := le_mul_of_one_le_right (Nat.cast_nonneg _) one
    have cap := mul_le_mul_of_nonneg_right (cal.covers S.card) (by linarith : 0≤s)
    change _ ≤ B S.card*η*(n:ℝ)^(k-S.card)/2
    rw [mul_assoc]
    change _ ≤ B S.card*s/2
    linarith only [src,step,cap])
  intro C cs cg
  apply le_trans _ (all C ⟨cs,cg⟩)
  apply Nat.cast_le.mpr
  exact Finset.card_le_card (Finset.filter_subset_filter _ ((Finset.filter_subset ..).trans Finset.sdiff_subset))

omit [DecidableEq P] in
/-- Use physical placement checks to append the batch to the actual labelled
replacement history. Distinct labels may represent repeated lower-rank faces. -/
theorem replace_of_placement (D : IncidenceMap E U J V) {queries : Set (Finset V)}
    {threshold : ℕ → ℝ} {g width : ℕ} {parents : Finset U} {W : Finset E}
    (before : Prefix D queries (fun S => threshold S.card) width parents W)
    (dropped newParents : Finset U) (discarded added : Finset E)
    (available : ∀ e ∈ added, D.dependencies e ⊆ (parents \ dropped) ∪ newParents)
    (addresses : ∀ e ∈ added, ∀ e' ∈ retained D W discarded dropped ∪ added,
        (D.parent e,D.address e) = (D.parent e',D.address e') → e = e')
    (bounded : added.card≤width) (ranks : ∀ S∈queries, S.card≤g)
    (F : Finset (NamedSet P V)) (f : P→V) (pattern : E→NamedSet P V)
    (realized : ∀ e∈added, pattern e∈F ∧ D.face e=realize f (pattern e) ∧ (pattern e).1 ⊆ D.oldPart e)
    (checks : ∀ b∈F, ∀ S⊆realize f b, S.card≤g → ¬S⊆b.1 →
      ((through D.face (retained D W discarded dropped) S).card:ℝ) < threshold S.card) :
    Prefix D queries (fun S => threshold S.card) width ((parents \ dropped) ∪ newParents)
      (retained D W discarded dropped ∪ added) := by
  apply before.replace dropped newParents discarded added available addresses bounded
  rintro S hs ⟨e,he⟩
  obtain ⟨th,var⟩ := Finset.mem_filter.mp he
  obtain ⟨he,sub⟩ := Finset.mem_filter.mp th
  obtain ⟨mem,eq,old⟩ := realized e he
  exact checks _ mem _ (eq ▸ sub) (ranks S hs) (fun ho => var (ho.trans old))

/-- Actual label class for one required part. -/
def labelClass {q : ℕ} (n : ℕ) (c : Fin q) : Finset (Fin q × Fin n) :=
  Finset.univ.image (Prod.mk c)

@[simp] theorem mem_labelClass {q n : ℕ} {c : Fin q} {v : Fin q × Fin n} :
    v ∈ labelClass n c ↔ v.1=c := by cases v; simp [labelClass,eq_comm]

@[simp] theorem card_labelClass {q n : ℕ} (c : Fin q) : (labelClass n c).card=n := by
  simp [labelClass,Finset.card_image_of_injective _ (show Function.Injective (Prod.mk c : Fin n→_) by
    intro x y eq; exact (Prod.mk.inj eq).2)]

/-- Facewise transversality of the named parts supplies the compatible
alphabets used by the one-label placement count. -/
theorem compatible_parts {q n : ℕ} (part : P → Fin q) (F : Finset (NamedSet P (Fin q × Fin n)))
    (oldParts : ∀ b∈F, ∀ i∈b.2, ∀ v∈b.1, v.1 ≠ part i)
    (newParts : ∀ b∈F, Set.InjOn part b.2) :
    Compatible Finset.univ (fun i => labelClass n (part i)) F := by
  intro b hb i hi
  refine Or.inr (Finset.disjoint_left.mpr ?_)
  intro v hv hin
  have eq := mem_labelClass.mp hv
  rcases Finset.mem_union.mp hin with ho|hf
  · exact oldParts b hb i hi v ho eq
  · obtain ⟨j,hj,hv⟩ := Finset.mem_biUnion.mp hf
    exact (Finset.mem_erase.mp hj).1 (newParts b hb (Finset.mem_erase.mp hj).2 hi ((mem_labelClass.mp hv).symm.trans eq))

omit [DecidableEq P] in
/-- Physical coordinate labels realize exactly the assigned parts, including
the fixed labels. Thus the transversal named face remains transversal. -/
theorem realize_parts {q n : ℕ} (part : P → Fin q) (b : NamedSet P (Fin q × Fin n))
    (f : P → Fin q × Fin n) (mem : ∀ i, f i ∈ labelClass n (part i)) :
    (realize f b).image Prod.fst = b.1.image Prod.fst ∪ b.2.image part := by
  rw [realize,Finset.image_union,Finset.image_image]
  exact congrArg (b.1.image Prod.fst ∪ ·) (Finset.image_congr fun i _ => mem_labelClass.mp (mem i))

end DesignThresholds.Replacement
