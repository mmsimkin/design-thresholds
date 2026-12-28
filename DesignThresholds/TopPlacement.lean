module

public import DesignThresholds.PhysicalLevel
public import DesignThresholds.PrivateLabels

@[expose] public section

/-! Simultaneous sparse placement of all named ordinary top-rank copy patterns. -/
noncomputable section
namespace DesignThresholds.Template.TopPlacement
open Replacement Signed
abbrev Site (n : ℕ) := Finset (Fin n)

def packing {J V : Type*} [DecidableEq V] (F : Finset (NamedSet J V)) (σ : J→V) :=
  F.image (realize σ)

private theorem indicator_mem {V : Type*} [DecidableEq V] {F : Finset (Finset V)} {B : Finset V} :
    Copies.indicator F B ≠ 0 ↔ B∈F := by
  by_cases h : B∈F <;> simp [Copies.indicator,h]

private theorem indicator_mass {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (U : Finset V) (r : ℕ) :
    mass U r (Copies.indicator F) ≤ F.card := by
  classical
  simp only [mass,Copies.indicator,apply_ite Int.natAbs,Int.natAbs_one,Int.natAbs_zero,← Finset.sum_filter,
    Finset.sum_const,smul_eq_mul,mul_one]
  exact Finset.card_le_card (fun _ h => (Finset.mem_filter.mp h).2)

private theorem occurs {n r : ℕ} (X H : Finset (Site n)) (v : Site n → Weights (Fin n))
    (B : Site n) (rank : B.card=r) (present : B∈X ∨ ∃ S∈H, v S B≠0) :
    B ∈ (levelOccurrences Finset.univ r X H v).image Sigma.fst := by
  classical
  let cnt := (if B∈X then 1 else 0) + ∑ T∈H, (v T B).natAbs
  have pos : 0<cnt := by
    rcases present with fixed|⟨S,hs,nz⟩
    · simp [cnt,fixed]
    · exact (Int.natAbs_pos.mpr nz).trans_le ((Finset.single_le_sum (f:=fun T => (v T B).natAbs)
        (fun _ _ => Nat.zero_le _) hs).trans (Nat.le_add_left ..))
  exact Finset.mem_image.mpr ⟨⟨B,0⟩,Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rank⟩,
    Finset.mem_range.mpr pos⟩,rfl⟩

/-- At a complete named site each physical row retains the preceding signed
support containing its placement-time old part. -/
structure SitePacking {n h : ℕ} {J : Type*} [DecidableEq J] (S O : Site n) (pat : Finset (NamedSet J (Fin n)))
    (P : Site n→Weights (Fin n)) (X forbidden : Finset (Site n)) (good : Site n→Prop)
    (σ : J→Fin n) (v : Weights (Fin n)) (W : Site n) (p : ℕ := h) : Prop where
  injective : Function.Injective σ
  off : ∀ i, σ i∉O
  weights : v=Copies.indicator (packing pat σ)
  disjoint : Disjoint O W
  private_eq [Fintype J] : W=Finset.univ.image σ
  faces : ∀ R∈packing pat σ, R.card=h+1 ∧ R∉X ∧ R∉forbidden ∧
    (∃ T∈S.powersetCard p, ∃ I∈ordinary n p, P T I≠0 ∧ R \ W⊆I) ∧
    ∀ C⊆R, C.card≤h → good C

private theorem saturated_load {n h p w : ℕ} {Ids : Site n → Type*} [∀ S, DecidableEq (Ids S)]
    (X H : Finset (Site n)) (rankX : X⊆ordinary n (h+1))
    (O W : Site n→Site n) (P v : Site n→Weights (Fin n)) (pat : ∀ S, Finset (NamedSet (Ids S) (Fin n)))
    (σ : ∀ S, Ids S→Fin n) (F : Finset (Site n)) (good : Site n→Prop)
    (stored : ∀ S∈H, SitePacking (h:=h) S (O S) (pat S) P X F good (σ S) (v S) (W S) p)
    (bounded : ∀ S∈H, (pat S).card≤w)
    {M e A ε : ℝ} (hA : 0≤A) (hε : 0≤ε)
    (ridgeX : ∀ C : Site n, C.card=h → ((star X C).card:ℝ)≤A*ε*n)
    (exts : ∀ T∈ordinary n p, ((star H T).card:ℝ)≤e)
    (lower : ∀ C : Site n, C.card≤h →
      (∑ T∈ordinary n p, (signedDegree Finset.univ p (P T) C:ℝ))*e*w≤M*ε*(n:ℝ)^(h+1-C.card))
    (B : ℕ→ℝ) (cap : ∀ j, 2*((A+M)+w) ≤ B j) (np : 0<n) (scale : 1≤ε*n)
    (variableCap : ∀ C : Site n, C.card≤h →
      (variableDegree Finset.univ (h+1) H v W C:ℝ)≤B C.card*ε*(n:ℝ)^(h+1-C.card)/2+w)
    (C : Site n) (small : C.card≤h) :
    ((through Sigma.fst (levelOccurrences Finset.univ (h+1) X H v) C).card:ℝ) ≤ B C.card*ε*(n:ℝ)^(h+1-C.card) := by
  classical
  have charge := signed_old_charge_at (h:=h) Finset.univ H W P v w (fun S hs => by
    rw [(stored S hs).weights]
    exact (indicator_mass ..).trans (Finset.card_image_le.trans (bounded S hs)))
    (fun S hs Z nz => by
      rw [(stored S hs).weights] at nz
      exact ((stored S hs).faces Z (indicator_mem.mp nz)).2.2.2.1)
    e exts C
  have old := charge.trans (lower C small)
  have ident := below_ridge X rankX (mul_nonneg hA hε) ridgeX C small
  have source := mul_le_mul_of_nonneg_right (cap C.card)
    (mul_nonneg hε (pow_nonneg (Nat.cast_nonneg n) (h+1-C.card)))
  have one : 1≤ε*(n:ℝ)^(h+1-C.card) := by
    apply scale.trans (mul_le_mul_of_nonneg_left _ hε)
    calc
      (n:ℝ) = (n:ℝ)^1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by exact_mod_cast np) (by omega)
  have width := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) w) one
  have var := variableCap C small
  rw [degree_levelOccurrences _ _ _ _ _ rankX,split_signedDegree _ _ _ v W,
    Nat.cast_add,Nat.cast_add,Nat.cast_sum]
  change ((through id X C).card:ℝ)+_ ≤ _
  linarith only [old,ident,source,width,var]


/-- Data obtained by expanding a signed filling into named physical faces. -/
structure PatternData {n h : ℕ} {J : Type*} (S O : Site n) (pat : Finset (NamedSet J (Fin n)))
    (P : Site n→Weights (Fin n)) (p : ℕ := h) : Prop where
  inside : ∀ t∈pat, t.1⊆O
  arities : ∀ t∈pat, arity t=h+1
  parent : ∀ t∈pat, ∃ T∈S.powersetCard p, ∃ I∈ordinary n p, P T I≠0 ∧ t.1⊆I

private theorem place_one {n h p w Q labels n₀ : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (S O : Site n) (pat : Finset (NamedSet J (Fin n))) (P : Site n→Weights (Fin n))
    (X H forbidden : Finset (Site n)) (v : Site n→Weights (Fin n)) (good : Site n→Prop) [DecidablePred good]
    (data : PatternData (h:=h) S O pat P p)
    (oldSize : ∀ t∈pat, t.1.card≤h)
    (proper : ∀ T∈S.powersetCard p, ∀ I∈ordinary n p, P T I≠0 → ∀ C⊆I, C.card≤h → good C)
    (labelCap : O.card+Fintype.card J≤labels) (facesCap : pat.card*2^(h+1)≤Q)
    {B : ℕ→ℝ} {M A δ ε δ₀ ε₀ : ℝ}
    (cal : PlacementCalibration (h+1) Q labels w M A B δ₀ ε₀ n₀)
    (hn : n₀≤n) (hε : 0<ε) (hδ : δ≤δ₀) (εsmall : ε≤ε₀) (hA : 0≤A)
    (missing : ∀ C : Site n, C.card<h → good C →
      ((Finset.univ.filter (fun x => x∉C ∧ ¬good (insert x C))).card:ℝ) ≤ δ*n)
    (avoid : ∀ C : Site n, C.card=h → good C → ((forbidden.filter (C⊆·)).card:ℝ)≤(δ+A*ε)*n)
    (load : ∀ C : Site n, C.card≤h →
      ((through Sigma.fst (levelOccurrences Finset.univ (h+1) X H v) C).card:ℝ) ≤ B C.card*ε*(n:ℝ)^(h+1-C.card)) :
    ∃ σ : J→Fin n,
      SitePacking (h:=h) S O pat P X forbidden good σ (Copies.indicator (packing pat σ)) (Finset.univ.image σ) p ∧
      (∀ R∈packing pat σ, R∉(levelOccurrences Finset.univ (h+1) X H v).image Sigma.fst) ∧
      ∀ R∈packing pat σ, ∀ C⊆R, C.card≤h → ¬C⊆O →
        ((through Sigma.fst (levelOccurrences Finset.univ (h+1) X H v) C).card:ℝ)<B C.card*ε*(n:ℝ)^(h+1-C.card)/2 := by
  classical
  let kept := levelOccurrences Finset.univ (h+1) X H v
  obtain ⟨σ,_,inj,off,_,checks⟩ := place_bounded pat O Finset.univ (fun _ => Finset.univ) Sigma.fst kept forbidden good
    (η:=ε) (ε:=ε) cal (le_refl _) (by omega) hn hε hδ hA labelCap facesCap (fun _ => by simp)
    (fun _ => Finset.subset_univ _) (fun e he => (Finset.mem_powersetCard.mp (Finset.mem_sigma.mp he).1).2)
    (fun C _ sz => load C sz) (fun _ C _ sz gd _ => by
      convert missing C sz gd using 2
      congr 1
      ext x
      simp) (fun _ => ⟨rfl,εsmall,fun C _ => avoid C⟩) (Finset.subset_univ _) data.inside data.arities
    oldSize
    (fun t ht C ct => by obtain ⟨T,ht,I,hi,nz,sub⟩ := data.parent t ht
                         exact proper T ht I hi nz C (ct.trans sub) ((Finset.card_le_card ct).trans (oldSize t ‹t∈pat›)))
    (fun _ _ _ _ => Or.inl rfl)
  have rank (t) (ht:t∈pat) : (realize σ t).card=h+1 :=
    (card_realize _ _ O inj off (data.inside t ht)).trans (data.arities t ht)
  have full (t) (ht:t∈pat) := (checks t ht _ (Finset.Subset.refl _)).2 (by rw [rank t ht]; omega)
  refine ⟨σ,⟨inj,off,rfl,?_,by intro; ext x; simp,?_⟩,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro x hx mem
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp mem
    exact off i hx
  · intro R hr
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hr
    have sz := rank t ht
    obtain ⟨T,tt,I,ii,nz,old⟩ := data.parent t ht
    refine ⟨sz,fun hx => (full t ht).2 (occurs X H v _ sz (Or.inl hx)),(full t ht).1,⟨T,tt,I,ii,nz,?_⟩,
      fun C sub cg => ((checks t ht C sub).1 cg).1⟩
    intro x mem
    obtain ⟨xm,absent⟩ := Finset.mem_sdiff.mp mem
    rcases Finset.mem_union.mp xm with xo|xn
    · exact old xo
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp xn
      exact (absent (Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim
  · intro R hr
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hr
    exact (full t ht).2
  · intro R hr C sub cg outside
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hr
    exact ((checks t ht C sub).1 cg).2 (fun old => outside (old.trans (data.inside t ht)))


/-- The state after a set of top-rank sites has been placed. The packing
at each site and the placement-time distinction between old and new vertices
are retained when other sites are discarded. -/
structure Stage {n h w : ℕ} {Ids : Site n→Type*} [∀ S,DecidableEq (Ids S)]
    (X H forbidden : Finset (Site n)) (O : Site n→Site n) (P : Site n→Weights (Fin n))
    (pat : ∀ S, Finset (NamedSet (Ids S) (Fin n))) (good : Site n→Prop) (B : ℕ→ℝ) (ε : ℝ)
    (σ : ∀ S, Ids S→Fin n) (v : Site n→Weights (Fin n)) (W : Site n→Site n) (p : ℕ := h) : Prop where
  records : ∀ S∈H, SitePacking (h:=h) S (O S) (pat S) P X forbidden good (σ S) (v S) (W S) p
  distinct : ∀ S∈H, ∀ T∈H, S≠T → Disjoint (packing (pat S) (σ S)) (packing (pat T) (σ T))
  budget : ∀ C : Site n, C.card≤h → (variableDegree Finset.univ (h+1) H v W C:ℝ) ≤
    B C.card*ε*(n:ℝ)^(h+1-C.card)/2+w

/-- Restrict an earlier physical state to the surviving sites. The certified
variable loads can only drop, and the fixed and forbidden families may be
changed whenever the retained physical faces still avoid them. -/
theorem Stage.retain {n h p w : ℕ} {Ids : Site n→Type*} [∀ S,DecidableEq (Ids S)]
    {X H forbidden : Finset (Site n)} {O : Site n→Site n} {P : Site n→Weights (Fin n)}
    {pat : ∀ S, Finset (NamedSet (Ids S) (Fin n))} {good : Site n→Prop} {B : ℕ→ℝ} {ε : ℝ}
    {σ : ∀ S, Ids S→Fin n} {v : Site n→Weights (Fin n)} {W : Site n→Site n}
    (state : Stage (h:=h) (w:=w) X H forbidden O P pat good B ε σ v W p)
    (kept : Finset (Site n)) (sub : kept⊆H)
    (X' forbidden' : Finset (Site n)) (P' : Site n→Weights (Fin n)) (good' : Site n→Prop)
    (previous : ∀ S∈kept, ∀ T∈S.powersetCard p, P' T=P T)
    (valid : ∀ S∈kept, ∀ R∈packing (pat S) (σ S), R∉X' ∧ R∉forbidden' ∧ ∀ C⊆R, C.card≤h → good' C) :
    Stage (h:=h) (w:=w) X' kept forbidden' O P' pat good' B ε σ v W p := by
  refine ⟨?_,fun S hs T ht => state.distinct S (sub hs) T (sub ht),?_⟩
  · intro S hs
    have old := state.records S (sub hs)
    refine ⟨old.injective,old.off,old.weights,old.disjoint,old.private_eq,?_⟩
    intro R hr
    obtain ⟨sz,_,_,⟨T,tt,I,ii,nz,inside⟩,_⟩ := old.faces R hr
    obtain ⟨a,b,g⟩ := valid S hs R hr
    exact ⟨sz,a,b,⟨T,tt,I,ii,(previous S hs T tt).symm ▸ nz,inside⟩,g⟩
  · intro C sz
    exact (Nat.cast_le.mpr (variableDegree_mono _ _ sub _ _ _)).trans (state.budget C sz)

private theorem sparse_union {n h p w : ℕ} {Ids : Site n→Type*} [∀ S,DecidableEq (Ids S)]
    {X H forbidden : Finset (Site n)} {O : Site n→Site n} {P : Site n→Weights (Fin n)}
    {pat : ∀ S, Finset (NamedSet (Ids S) (Fin n))} {good : Site n→Prop} {B : ℕ→ℝ} {ε : ℝ}
    {σ : ∀ S, Ids S→Fin n} {v : Site n→Weights (Fin n)} {W : Site n→Site n}
    (state : Stage (h:=h) (w:=w) X H forbidden O P pat good B ε σ v W p)
    (rankX : X⊆ordinary n (h+1)) (C : Site n) :
    degree (X∪H.biUnion (fun S => packing (pat S) (σ S))) C ≤
      (through Sigma.fst (levelOccurrences Finset.univ (h+1) X H v) C).card := by
  classical
  let kept := levelOccurrences Finset.univ (h+1) X H v
  apply le_trans (b := ((through Sigma.fst kept C).image Sigma.fst).card) _ Finset.card_image_le
  apply Finset.card_le_card
  intro R hr
  obtain ⟨mem,inc⟩ := Finset.mem_filter.mp hr
  have actual : R∈kept.image Sigma.fst := by
    rcases Finset.mem_union.mp mem with fixed|sites
    · exact occurs X H v R (mem_ordinary.mp (rankX fixed)) (Or.inl fixed)
    · obtain ⟨S,hs,hr⟩ := Finset.mem_biUnion.mp sites
      have recd := state.records S hs
      exact occurs X H v R (recd.faces R hr).1 (Or.inr ⟨S,hs,recd.weights ▸ indicator_mem.mpr hr⟩)
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp actual
  exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨he,inc⟩)

/-- Fill every vacant top-rank site, with a single simultaneous bound on
the degrees of the union of the fixed family and all physical copies.
Assignments at the retained sites are literally unchanged. -/
theorem refill_named {n h p w labels n₀ : ℕ} {Ids : Site n→Type*} [∀ S,Fintype (Ids S)] [∀ S,DecidableEq (Ids S)]
    (X sites seed forbidden : Finset (Site n)) (subset : seed⊆sites) (rankX : X⊆ordinary n (h+1))
    (O : Site n→Site n) (P : Site n→Weights (Fin n)) (pat : ∀ S, Finset (NamedSet (Ids S) (Fin n)))
    (good : Site n→Prop) [DecidablePred good]
    (data : ∀ S∈sites \ seed, PatternData (h:=h) S (O S) (pat S) P p)
    (oldSize : ∀ S∈sites \ seed, ∀ t∈pat S, t.1.card≤h)
    (proper : ∀ S∈sites \ seed, ∀ T∈S.powersetCard p, ∀ I∈ordinary n p, P T I≠0 → ∀ C⊆I, C.card≤h → good C)
    (labelCap : ∀ S∈sites \ seed, (O S).card+Fintype.card (Ids S)≤labels) (bounded : ∀ S∈sites,(pat S).card≤w)
    {B : ℕ→ℝ} {M e A F δ ε δ₀ ε₀ : ℝ} (hA : 0≤A) (hF : 0≤F)
    (cal : PlacementCalibration (h+1) (w*2^(h+1)) labels w (A+M) F B δ₀ ε₀ n₀)
    (hn : n₀≤n) (hε : 0<ε) (hδ : δ≤δ₀) (εsmall : ε≤ε₀) (scale : 1≤ε*n)
    (missing : ∀ C : Site n, C.card<h → good C →
      ((Finset.univ.filter (fun x => x∉C ∧ ¬good (insert x C))).card:ℝ) ≤ δ*n)
    (avoid : ∀ C : Site n, C.card=h → good C → ((forbidden.filter (C⊆·)).card:ℝ)≤(δ+F*ε)*n)
    (ridgeX : ∀ C : Site n, C.card=h → ((star X C).card:ℝ)≤A*ε*n)
    (exts : ∀ T∈ordinary n p, ((star sites T).card:ℝ)≤e)
    (lower : ∀ C : Site n, C.card≤h →
      (∑ T∈ordinary n p, (signedDegree Finset.univ p (P T) C:ℝ))*e*w≤M*ε*(n:ℝ)^(h+1-C.card))
    (σ₀ : ∀ S, Ids S→Fin n) (v₀ : Site n→Weights (Fin n)) (W₀ : Site n→Site n)
    (base : Stage (h:=h) (w:=w) X seed forbidden O P pat good B ε σ₀ v₀ W₀ p) :
    ∃ (σ : ∀ S, Ids S→Fin n) (v : Site n→Weights (Fin n)) (W : Site n→Site n),
      Stage (h:=h) (w:=w) X sites forbidden O P pat good B ε σ v W p ∧
      (∀ S∈seed, σ S=σ₀ S ∧ v S=v₀ S ∧ W S=W₀ S) ∧
      ∀ C : Site n, C.card≤h → (degree (X∪sites.biUnion (fun S => packing (pat S) (σ S))) C:ℝ) ≤
        B C.card*ε*(n:ℝ)^(h+1-C.card) := by
  classical
  have npos := (cal.large n hn).1
  have load {H : Finset (Site n)} {σ v W} (inc : H⊆sites)
      (st : Stage (h:=h) (w:=w) X H forbidden O P pat good B ε σ v W p) (C : Site n) (sz : C.card≤h) :=
    saturated_load X H rankX O W P v pat σ forbidden good st.records (fun S hs => bounded S (inc hs))
      hA hε.le ridgeX (fun T ht => (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset_filter _ inc))).trans (exts T ht))
      lower B cal.covers npos scale st.budget C sz
  let unchanged := fun (σ : ∀ S, Ids S→Fin n) (v : Site n→Weights (Fin n)) (W : Site n→Site n) =>
    ∀ S∈seed, σ S=σ₀ S ∧ v S=v₀ S ∧ W S=W₀ S
  have build (tail : Finset (Site n)) (allowed : tail⊆sites \ seed) :
      ∃ σ v W, Stage (h:=h) (w:=w) X (seed∪tail) forbidden O P pat good B ε σ v W p ∧ unchanged σ v W := by
    induction tail using Finset.induction_on with
    | empty => exact ⟨σ₀,v₀,W₀,by simpa using base,fun _ _ => ⟨rfl,rfl,rfl⟩⟩
    | @insert S tail outside ih =>
      have legal := allowed (Finset.mem_insert_self S tail)
      obtain ⟨hs,noSeed⟩ := Finset.mem_sdiff.mp legal
      have tailIn := (Finset.subset_insert S tail).trans allowed
      let H := seed∪tail
      have inc : H⊆sites := Finset.union_subset subset (tailIn.trans Finset.sdiff_subset)
      have absent : S∉H := fun m => (Finset.mem_union.mp m).elim noSeed outside
      obtain ⟨σ,v,W,st,same⟩ := ih tailIn
      obtain ⟨f,recd,avoids,tests⟩ := place_one S (O S) (pat S) P X H forbidden v good (data S legal) (oldSize S legal) (proper S legal)
        (labelCap S legal) (Nat.mul_le_mul_right _ (bounded S hs)) cal hn hε hδ εsmall hF missing avoid (load inc st)
      let z := Copies.indicator (packing (pat S) f)
      let fresh := Finset.univ.image f
      have sep (T) (ht:T∈H) : Disjoint (packing (pat S) f) (packing (pat T) (σ T)) := by
        apply Finset.disjoint_left.mpr
        intro R mem used
        have old := st.records T ht
        exact avoids R mem (occurs X H v R (old.faces R used).1 (Or.inr ⟨T,ht,old.weights ▸ indicator_mem.mpr used⟩))
      rw [Finset.union_insert]
      refine ⟨Function.update σ S f,Function.update v S z,Function.update W S fresh,⟨?_,?_,?_⟩,?_⟩
      · intro T ht
        rcases Finset.mem_insert.mp ht with eq|old
        · subst T
          simpa only [Function.update_self] using recd
        · have ne : T≠S := fun eq => absent (eq ▸ old)
          simpa only [Function.update_of_ne ne] using st.records T old
      · intro T ht U hu different
        rcases Finset.mem_insert.mp ht with eq|oldT
        · subst T
          have ne := Ne.symm different
          have oldU := Finset.mem_of_mem_insert_of_ne hu ne
          simpa only [Function.update_self,Function.update_of_ne ne] using sep U oldU
        have tne : T≠S := fun eq => absent (eq ▸ oldT)
        rcases Finset.mem_insert.mp hu with eq|oldU
        · subst U
          simpa only [Function.update_self,Function.update_of_ne tne] using (sep T oldT).symm
        · have une : U≠S := fun eq => absent (eq ▸ oldU)
          simpa only [Function.update_of_ne tne,Function.update_of_ne une] using st.distinct T oldT U oldU different
      · apply variable_invariant_step absent rankX v W z
          ((indicator_mass ..).trans (Finset.card_image_le.trans (bounded S hs))) recd.disjoint _ st.budget
        intro R nz
        exact tests R (indicator_mem.mp nz)
      · intro T ht
        have ne : T≠S := fun eq => noSeed (eq ▸ ht)
        simpa only [Function.update_of_ne ne] using same T ht
  obtain ⟨σ,v,W,st,stable⟩ := build (sites \ seed) (Finset.Subset.refl _)
  rw [Finset.union_sdiff_of_subset subset] at st
  exact ⟨σ,v,W,st,stable,fun C sz => (Nat.cast_le.mpr (sparse_union st rankX C)).trans (load (Finset.Subset.refl _) st C sz)⟩

/-- Sparse top-rank copies charged to the h-dimensional lower records. -/
theorem refill_top {n h w labels n₀ : ℕ} {Ids : Site n→Type*} [∀ S,Fintype (Ids S)] [∀ S,DecidableEq (Ids S)]
    (X sites seed forbidden : Finset (Site n)) (subset : seed⊆sites) (rankX : X⊆ordinary n (h+1))
    (O : Site n→Site n) (P : Site n→Weights (Fin n)) (pat : ∀ S, Finset (NamedSet (Ids S) (Fin n)))
    (good : Site n→Prop) [DecidablePred good]
    (data : ∀ S∈sites \ seed, PatternData (h:=h) S (O S) (pat S) P)
    (proper : ∀ S∈sites \ seed, ∀ T∈S.powersetCard h, ∀ I∈ordinary n h, P T I≠0 → ∀ C⊆I, good C)
    (labelCap : ∀ S∈sites \ seed, (O S).card+Fintype.card (Ids S)≤labels) (bounded : ∀ S∈sites,(pat S).card≤w)
    {B : ℕ→ℝ} {K R A F δ ε δ₀ ε₀ : ℝ} (_hK : 0≤K) (hR : 0≤R) (hA : 0≤A) (hF : 0≤F)
    (cal : PlacementCalibration (h+1) (w*2^(h+1)) labels w (A+K*R*w) F B δ₀ ε₀ n₀)
    (hn : n₀≤n) (hε : 0<ε) (hδ : δ≤δ₀) (εsmall : ε≤ε₀) (scale : 1≤ε*n)
    (missing : ∀ C : Site n, C.card<h → good C →
      ((Finset.univ.filter (fun x => x∉C ∧ ¬good (insert x C))).card:ℝ) ≤ δ*n)
    (avoid : ∀ C : Site n, C.card=h → good C → ((forbidden.filter (C⊆·)).card:ℝ)≤(δ+F*ε)*n)
    (ridgeX : ∀ C : Site n, C.card=h → ((star X C).card:ℝ)≤A*ε*n)
    (exts : ∀ T∈ordinary n h, ((star sites T).card:ℝ)≤R*ε*n)
    (lower : ∀ C : Site n, C.card≤h →
      (∑ T∈ordinary n h, (signedDegree Finset.univ h (P T) C:ℝ))≤K*(n:ℝ)^(h-C.card))
    (σ₀ : ∀ S, Ids S→Fin n) (v₀ : Site n→Weights (Fin n)) (W₀ : Site n→Site n)
    (base : Stage (h:=h) (w:=w) X seed forbidden O P pat good B ε σ₀ v₀ W₀) :
    ∃ (σ : ∀ S, Ids S→Fin n) (v : Site n→Weights (Fin n)) (W : Site n→Site n),
      Stage (h:=h) (w:=w) X sites forbidden O P pat good B ε σ v W ∧
      (∀ S∈seed, σ S=σ₀ S ∧ v S=v₀ S ∧ W S=W₀ S) ∧
      ∀ C : Site n, C.card≤h → (degree (X∪sites.biUnion (fun S => packing (pat S) (σ S))) C:ℝ) ≤
        B C.card*ε*(n:ℝ)^(h+1-C.card) := by
  apply refill_named X sites seed forbidden subset rankX O P pat good data (fun S hs t ht => ?_)
    (fun S hs T ht I hi nz C sub _ => proper S hs T ht I hi nz C sub) labelCap bounded hA hF cal hn hε hδ εsmall scale
    missing avoid ridgeX exts (fun C small => ?_) σ₀ v₀ W₀ base
  · obtain ⟨T,_,I,hi,_,inc⟩ := (data S hs).parent t ht
    exact (Finset.card_le_card inc).trans (mem_ordinary.mp hi).le
  · apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (lower C small)
      (mul_nonneg (mul_nonneg hR hε.le) (Nat.cast_nonneg n))) (Nat.cast_nonneg w)).trans_eq
    rw [show h+1-C.card=(h-C.card)+1 by omega,pow_succ]
    ring

end DesignThresholds.Template.TopPlacement
