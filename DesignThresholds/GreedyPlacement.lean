module

public import DesignThresholds.ReplacementLoads
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Physical greedy embeddings of one bounded replacement pattern in §4. -/
noncomputable section
namespace DesignThresholds.Replacement

attribute [local instance] Classical.propDecidable

variable {P V E : Type*} [DecidableEq P] [DecidableEq V] [DecidableEq E]

/-- A named pattern set has physical old labels and private variable positions. -/
abbrev NamedSet (P V : Type*) := Finset V × Finset P

def realize (f : P → V) (t : NamedSet P V) := t.1 ∪ t.2.image f

def arity (t : NamedSet P V) := t.1.card + t.2.card

/-- Including every subface lets each test be performed as its last new label is assigned. -/
def subfaces (F : Finset (NamedSet P V)) :=
  F.biUnion fun t => t.1.powerset ×ˢ t.2.powerset

theorem mem_subfaces {F : Finset (NamedSet P V)} {t : NamedSet P V} :
    t ∈ subfaces F ↔ ∃ b ∈ F, t.1 ⊆ b.1 ∧ t.2 ⊆ b.2 := by simp [subfaces]

/-- A fresh label is chosen inside its prescribed alphabet. In a partite pattern
its part must be different from the other parts used by that face. An ordinary
pattern uses the entire ambient vertex set for every alphabet. -/
def Compatible (ambient : Finset V) (alphabet : P → Finset V) (F : Finset (NamedSet P V)) : Prop :=
  ∀ b ∈ F, ∀ i ∈ b.2, alphabet i = ambient ∨
    Disjoint (alphabet i) (b.1 ∪ (b.2.erase i).biUnion alphabet)

private theorem card_insert_test (C L : Finset V) (bad : Finset (Finset V)) :
    (L.filter (fun x => x ∉ C ∧ insert x C ∈ bad)).card ≤ (bad.filter (C ⊆ ·)).card := by
  apply Finset.card_le_card_of_injOn (fun x => insert x C)
  · intro x hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).2.2,Finset.subset_insert ..⟩
  · intro x hx y _ eq
    change insert x C = insert y C at eq
    have mem : x ∈ insert y C := eq ▸ Finset.mem_insert_self x C
    exact (Finset.mem_insert.mp mem).resolve_right (Finset.mem_filter.mp hx).2.1

omit [DecidableEq E] in
/-- One-label saturation cost from the current physical occurrence loads. -/
private theorem saturation_choices (face : E → Finset V) (W : Finset E) (ambient C L : Finset V)
    (k j : ℕ) (hC : C.card = j) (hCsub : C ⊆ ambient) (hL : L ⊆ ambient) (hjk : j+1 ≤ k)
    (rank : ∀ e ∈ W, (face e).card = k) {n η α : ℝ} (hn : 0 < n) (hη : 0 < η)
    (B : ℕ → ℝ) (hB : 0 < B (j+1)) (hBc : 0 ≤ B j)
    (ratio : 2*(k:ℝ)*B j ≤ α*B (j+1))
    (load : ((through face W C).card:ℝ) ≤ B j*η*n^(k-j)) :
    let t := B (j+1)*η*n^(k-(j+1))/2
    ((L.filter (fun x => x ∉ C ∧ t ≤ ((through face W (insert x C)).card:ℝ))).card:ℝ) ≤ α*n := by
  classical
  intro t
  let sat := (ambient.powersetCard (j+1)).filter fun S => C ⊆ S ∧ t ≤ ((through face W S).card:ℝ)
  have estimate := saturated_extensions_scaled face W ambient C k (j+1) (by omega) hjk rank hn hη hB
    (hC ▸ load)
  change (sat.card:ℝ) ≤ _ at estimate
  have bound := Finset.card_le_card_of_injOn
    (s := L.filter (fun x => x ∉ C ∧ t ≤ ((through face W (insert x C)).card:ℝ)))
    (t := sat) (fun x => insert x C) (by
      intro x hx
      obtain ⟨xl,out,hi⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.insert_subset (hL xl) hCsub,
        by rw [Finset.card_insert_of_notMem out,hC]⟩,Finset.subset_insert ..,hi⟩)
    (by
      intro x hx y _ eq
      change insert x C = insert y C at eq
      have mem : x ∈ insert y C := eq ▸ Finset.mem_insert_self x C
      exact (Finset.mem_insert.mp mem).resolve_right (Finset.mem_filter.mp hx).2.1)
  apply (Nat.cast_le.mpr bound).trans (estimate.trans ?_)
  rw [hC,show j+1-j=1 by omega,Nat.choose_one_right,pow_one]
  apply mul_le_mul_of_nonneg_right _ hn.le
  rw [div_le_iff₀ hB]
  have leK : ((k-j:ℕ):ℝ) ≤ k := Nat.cast_le.mpr (Nat.sub_le ..)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left leK (by norm_num : (0:ℝ) ≤ 2)) hBc).trans ratio

/-- Tests on the currently exposed named set. Saturation is required only for
sets using a fresh variable; a complete top-rank face must avoid forbidden and
previously used physical faces. -/
def LegalSet (good : Finset V → Prop) (face : E → Finset V) (W : Finset E)
    (forbidden : Finset (Finset V)) (threshold : ℕ → ℝ) (g : ℕ) (t : NamedSet P V) (S : Finset V) : Prop :=
  (arity t ≤ g → good S ∧ (t.2.Nonempty → ((through face W S).card:ℝ) < threshold (arity t))) ∧
  (g < arity t → S ∉ forbidden ∧ S ∉ W.image face)

omit [DecidableEq P] in
private theorem ambient_realize {A : Finset P} {f : P → V} {t : NamedSet P V}
    {ambient : Finset V} {alphabet : P → Finset V} (sub : t.2 ⊆ A) (old : t.1 ⊆ ambient)
    (alf : ∀ i ∈ A, f i ∈ alphabet i) (inside : ∀ i, alphabet i ⊆ ambient) :
    realize f t ⊆ ambient :=
  Finset.union_subset old (by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact inside i (alf i (sub hi)))

omit [DecidableEq P] in
private theorem arity_eq {A : Finset P} {f : P → V} {t : NamedSet P V} {old : Finset V}
    (inj : Set.InjOn f A) (off : ∀ i ∈ A, f i ∉ old) (h : t.2 ⊆ A) (ho : t.1 ⊆ old) :
    (realize f t).card = arity t := by
  rw [realize,Finset.card_union_of_disjoint,Finset.card_image_of_injOn (inj.mono h)]
  · rfl
  · apply Finset.disjoint_left.mpr
    intro x hx him
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp him
    exact off i (h hi) (ho hx)


/-- Numerical and physical input at the moment remaining labelled occurrences W
have been retained. The cost Γ n bounds all one-label exclusions for one test. -/
structure PlacementControls (ambient : Finset V) (alphabet : P → Finset V)
    (face : E → Finset V) (W : Finset E) (forbidden : Finset (Finset V))
    (good : Finset V → Prop) (k g n : ℕ) (η Γ : ℝ) (B : ℕ → ℝ) : Prop where
  positive : 0 < n
  scale_pos : 0 < η
  cost_nonneg : 0 ≤ Γ
  levels : k ≤ g+1
  alph_size : ∀ i, (alphabet i).card = n
  inside : ∀ i, alphabet i ⊆ ambient
  rank : ∀ e ∈ W, (face e).card = k
  positive_B : ∀ j ≤ g, 0 < B j
  load : ∀ C ⊆ ambient, C.card ≤ g → ((through face W C).card:ℝ) ≤ B C.card*η*(n:ℝ)^(k-C.card)
  lower_cost : ∃ δ α : ℝ, δ+α ≤ Γ ∧
    (∀ i C, C ⊆ ambient → C.card < g → good C → alphabet i = ambient ∨ Disjoint (alphabet i) C →
      (((alphabet i).filter (fun x => x ∉ C ∧ ¬ good (insert x C))).card:ℝ) ≤ δ*n) ∧
    (∀ j < g, 2*(k:ℝ)*B j ≤ α*B (j+1))
  full_cost : g < k → ∀ C ⊆ ambient, C.card = g → good C →
    ((forbidden.filter (C ⊆ ·)).card:ℝ) + B g*η*n ≤ Γ*n

omit [DecidableEq P] [DecidableEq E] in
private theorem one_label_cost {ambient : Finset V} {alphabet : P → Finset V}
    {face : E → Finset V} {W : Finset E} {forbidden : Finset (Finset V)}
    {good : Finset V → Prop} {k g n : ℕ} {η Γ : ℝ} {B : ℕ → ℝ}
    (control : PlacementControls ambient alphabet face W forbidden good k g n η Γ B)
    (i : P) (t : NamedSet P V) (C : Finset V) (hC : C ⊆ ambient) (hg : good C)
    (size : arity t = C.card+1) (hsk : arity t ≤ k)
    (avail : alphabet i = ambient ∨ Disjoint (alphabet i) C) :
    let legal := LegalSet (P := P) good face W forbidden (fun j => B j*η*(n:ℝ)^(k-j)/2) g
    (((alphabet i).filter (fun x => x ∉ C ∧ ¬ legal t (insert x C))).card:ℝ) ≤ Γ*n := by
  classical
  intro legal
  let L := alphabet i
  let j := C.card
  have jk : j+1 ≤ k := size ▸ hsk
  by_cases low : arity t ≤ g
  · obtain ⟨δ,α,cost,missing,ratio⟩ := control.lower_cost
    have jg : j < g := by omega
    let noGood := L.filter (fun x => x ∉ C ∧ ¬ good (insert x C))
    let sat := L.filter (fun x => x ∉ C ∧ B (j+1)*η*(n:ℝ)^(k-(j+1))/2 ≤ ((through face W (insert x C)).card:ℝ))
    have bound := saturation_choices face W ambient C L k j rfl hC (control.inside i) jk control.rank
      (Nat.cast_pos.mpr control.positive) control.scale_pos B (control.positive_B _ jg)
      (control.positive_B _ jg.le).le (ratio j jg) (control.load C hC jg.le)
    have sub : L.filter (fun x => x ∉ C ∧ ¬ legal t (insert x C)) ⊆ noGood ∪ sat := by
      intro x hx
      obtain ⟨xl,out,bad⟩ := Finset.mem_filter.mp hx
      by_cases h : good (insert x C)
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨xl,out,?_⟩)
        apply le_of_not_gt
        intro below
        exact bad ⟨fun _ => ⟨h,fun _ => by simpa only [size] using below⟩,fun hi => (hi.not_ge low).elim⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨xl,out,h⟩)
    have a : (noGood.card:ℝ) ≤ δ*n := missing i C hC jg hg avail
    have b : (sat.card:ℝ) ≤ α*n := bound
    have total := Nat.cast_le (α := ℝ).mpr ((Finset.card_le_card sub).trans (Finset.card_union_le ..))
    push_cast at total
    exact total.trans ((add_le_add a b).trans (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right cost (Nat.cast_nonneg _)))
  · have top := control.levels
    have jc : C.card = g := by omega
    have kg : k = g+1 := by omega
    let illegal := forbidden ∪ W.image face
    have inc : L.filter (fun x => x ∉ C ∧ ¬ legal t (insert x C)) ⊆
        L.filter (fun x => x ∉ C ∧ insert x C ∈ illegal) := by
      intro x hx
      obtain ⟨xl,out,bad⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨xl,out,?_⟩
      by_contra no
      exact bad ⟨fun h => (low h).elim,fun _ =>
        ⟨fun h => no (Finset.mem_union_left _ h),fun h => no (Finset.mem_union_right _ h)⟩⟩
    have imageBound : ((W.image face).filter (C ⊆ ·)).card ≤ (through face W C).card := by
      apply le_trans _ (Finset.card_image_le (f := face) (s := through face W C))
      apply Finset.card_le_card
      intro S hS
      obtain ⟨hm,hc⟩ := Finset.mem_filter.mp hS
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨he,hc⟩)
    have total := (Finset.card_le_card inc).trans (card_insert_test C L illegal)
    simp only [illegal,Finset.filter_union] at total
    have realBd := Nat.cast_le (α := ℝ).mpr (total.trans ((Finset.card_union_le ..).trans
      (Nat.add_le_add_left imageBound _)))
    push_cast at realBd
    have load := control.load C hC jc.le
    rw [jc,kg,show g+1-g=1 by omega,pow_one] at load
    exact realBd.trans ((add_le_add (le_refl _) load).trans (control.full_cost (by omega) C hC jc hg))

/-- A partial embedding has passed every test on its exposed coordinates. -/
private structure Prepared (F : Finset (NamedSet P V)) (old : Finset V) (alphabet : P → Finset V)
    (legal : NamedSet P V → Finset V → Prop) (A : Finset P) (f : P → V) : Prop where
  alphabet_mem : ∀ i ∈ A, f i ∈ alphabet i
  injectiveOn : Set.InjOn f A
  off : ∀ i ∈ A, f i ∉ old
  tests : ∀ t ∈ subfaces F, t.2 ⊆ A → legal t (realize f t)

private def eraseVar (i : P) (t : NamedSet P V) : NamedSet P V := (t.1,t.2.erase i)

private theorem erased_subface {F : Finset (NamedSet P V)} {t : NamedSet P V}
    (ht : t ∈ subfaces F) (i : P) : eraseVar i t ∈ subfaces F := by
  obtain ⟨b,hb,old,vars⟩ := mem_subfaces.mp ht
  exact mem_subfaces.mpr ⟨b,hb,old,(Finset.erase_subset ..).trans vars⟩

private theorem realize_update (f : P → V) (i : P) (x : V) (t : NamedSet P V) (hi : i ∈ t.2) :
    realize (Function.update f i x) t = insert x (realize f (eraseVar i t)) := by
  change t.1 ∪ t.2.image (Function.update f i x) = insert x (t.1 ∪ (t.2.erase i).image f)
  conv_lhs => rw [← Finset.insert_erase hi,Finset.image_insert,Function.update_self,Finset.union_insert]
  congr 2
  apply Finset.image_congr
  intro j hj
  exact Function.update_of_ne (Finset.mem_erase.mp hj).1 ..

private theorem pick_label {K P V : Type*} [DecidableEq K] [DecidableEq P] [DecidableEq V]
    [Fintype P] (old : Finset V) (A : Finset P) (f : P → V) (L : Finset V) (n : ℕ)
    (size : L.card=n) (T all : Finset K) (hT : T ⊆ all) (bad : K → Finset V) (b : ℝ)
    (hb : 0 ≤ b) (cost : ∀ t∈T, ((bad t).card:ℝ) ≤ b)
    (room : (old.card:ℝ)+Fintype.card P+all.card*b < n) :
    ∃ x ∈ L, x ∉ old ∧ x ∉ A.image f ∧ ∀ t∈T, x ∉ bad t := by
  classical
  let X := (old ∪ A.image f) ∪ T.biUnion bad
  suffices h : X.card < L.card by
    obtain ⟨x,hx,out⟩ := Finset.not_subset.mp (fun sub : L ⊆ X => h.not_ge (Finset.card_le_card sub))
    simpa [X] using (show ∃ x ∈ L, x ∉ X from ⟨x,hx,out⟩)
  have hsum := Finset.sum_le_sum cost
  have sumBound : (∑ t ∈ T, ((bad t).card:ℝ)) ≤ T.card*b := by simpa using hsum
  have bound : X.card ≤ old.card + Fintype.card P + ∑ t∈T, (bad t).card :=
    (Finset.card_union_le ..).trans (Nat.add_le_add ((Finset.card_union_le ..).trans
      (Nat.add_le_add_left (Finset.card_image_le.trans (Finset.card_le_univ _)) _)) Finset.card_biUnion_le)
  have total := Nat.cast_le (α := ℝ).mpr bound
  push_cast at total
  rw [size]
  exact Nat.cast_lt (α := ℝ).mp (total.trans_lt ((add_le_add (le_refl _)
    (sumBound.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hT)) hb))).trans_lt room))

private theorem extend {F : Finset (NamedSet P V)} {old : Finset V} {alphabet : P → Finset V}
    {legal : NamedSet P V → Finset V → Prop} {A : Finset P} {f : P → V}
    (h : Prepared F old alphabet legal A f) (i : P) (hi : i ∉ A)
    (old_sub : ∀ b∈F, b.1 ⊆ old) (x : V) (hx : x ∈ alphabet i) (xo : x ∉ old) (xa : x ∉ A.image f)
    (ok : ∀ t ∈ subfaces F, i ∈ t.2 → (t.2.erase i) ⊆ A → x ∉ realize f (eraseVar i t) →
      legal t (insert x (realize f (eraseVar i t)))) :
    Prepared F old alphabet legal (insert i A) (Function.update f i x) := by
  classical
  have prior {j} (hj : j ∈ A) : Function.update f i x j = f j :=
    Function.update_of_ne (show j ≠ i from fun eq => hi (eq ▸ hj)) ..
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · simpa using hx
    · simpa only [prior hj] using h.alphabet_mem j hj
  · rw [Finset.coe_insert,Set.injOn_insert (s := (A : Set P)) hi]
    refine ⟨(fun j hj k hk eq => h.injectiveOn hj hk (by simpa only [prior hj,prior hk] using eq)),?_⟩
    rintro ⟨j,hj,eq⟩
    rw [Function.update_self,prior hj] at eq
    exact xa (eq ▸ Finset.mem_image_of_mem f hj)
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · simpa using xo
    · simpa only [prior hj] using h.off j hj
  · intro t ht sub
    by_cases ii : i ∈ t.2
    · rw [realize_update f i x t ii]
      have er : t.2.erase i ⊆ A := by
        intro j hj
        exact (Finset.mem_insert.mp (sub (Finset.mem_erase.mp hj).2)).resolve_left (Finset.mem_erase.mp hj).1
      apply ok t ht ii er
      intro mem
      obtain ⟨b,hb,ho,_⟩ := mem_subfaces.mp ht
      rcases Finset.mem_union.mp mem with o|v
      · exact xo (old_sub b hb (ho o))
      · exact xa (Finset.image_subset_image er v)
    · have prev : t.2 ⊆ A := fun j hj => (Finset.mem_insert.mp (sub hj)).resolve_left (fun eq => ii (eq ▸ hj))
      have same : t.2.image (Function.update f i x) = t.2.image f := Finset.image_congr fun _ hj => prior (prev hj)
      simpa only [realize,same] using h.tests t ht prev


omit [DecidableEq E] in
/-- An injective placement of the private variables in their prescribed parts.
Every named subface passes its applicable goodness, saturation, and full-face
tests simultaneously in one physical embedding. -/
theorem greedy_placement [Fintype P] (F : Finset (NamedSet P V)) (old ambient : Finset V)
    (alphabet : P → Finset V) (face : E → Finset V) (W : Finset E) (forbidden : Finset (Finset V))
    (good : Finset V → Prop) (k g n : ℕ) (η Γ : ℝ) (B : ℕ → ℝ)
    (control : PlacementControls ambient alphabet face W forbidden good k g n η Γ B)
    (old_in : old ⊆ ambient) (old_sub : ∀ b∈F, b.1 ⊆ old)
    (uniform : ∀ b∈F, arity b = k) (old_size : ∀ b∈F, b.1.card ≤ g)
    (old_good : ∀ b∈F, ∀ C⊆b.1, good C) (compat : Compatible ambient alphabet F)
    (room : (old.card:ℝ)+Fintype.card P+(subfaces F).card*(Γ*n) < n) :
    ∃ f : P → V, (∀ i, f i ∈ alphabet i) ∧ Function.Injective f ∧ (∀ i, f i ∉ old) ∧
      ∀ t ∈ subfaces F, LegalSet good face W forbidden (fun j => B j*η*(n:ℝ)^(k-j)/2) g t (realize f t) := by
  classical
  let legal := LegalSet (P := P) good face W forbidden (fun j => B j*η*(n:ℝ)^(k-j)/2) g
  have partialEmb (A : Finset P) : ∃ f : P → V, Prepared F old alphabet legal A f := by
    induction A using Finset.induction_on with
    | empty =>
      let f (i : P) : V := (Finset.card_pos.mp (by rw [control.alph_size i]; exact control.positive)).choose
      refine ⟨f,⟨by simp,by simp,by simp,?_⟩⟩
      intro t ht sub
      obtain ⟨b,hb,ho,_⟩ := mem_subfaces.mp ht
      have emp : t.2 = ∅ := Finset.subset_empty.mp sub
      have low := (Finset.card_le_card ho).trans (old_size b hb)
      simpa [legal,LegalSet,realize,arity,emp,low] using old_good b hb t.1 ho
    | @insert i A hi ih =>
      obtain ⟨f,h⟩ := ih
      let T := (subfaces F).filter fun t => i ∈ t.2 ∧ t.2.erase i ⊆ A
      let C := fun t => realize f (eraseVar i t)
      let bad := fun t => (alphabet i).filter fun x => x ∉ C t ∧ ¬legal t (insert x (C t))
      have cost (t) (ht : t∈T) : ((bad t).card:ℝ) ≤ Γ*n := by
        obtain ⟨hs,ii,er⟩ := Finset.mem_filter.mp ht
        obtain ⟨b,hb,ho,hv⟩ := mem_subfaces.mp hs
        have within := ho.trans (old_sub b hb)
        have size : arity t = (C t).card+1 := by
          rw [show (C t).card = arity (eraseVar i t) from arity_eq h.injectiveOn h.off er within]
          unfold arity eraseVar
          dsimp
          rw [Nat.add_assoc,Finset.card_erase_add_one ii]
        have sk : arity t ≤ k := (Nat.add_le_add (Finset.card_le_card ho) (Finset.card_le_card hv)).trans_eq (uniform b hb)
        have cg : arity (eraseVar i t) ≤ g := by
          rw [← arity_eq h.injectiveOn h.off er within (t := eraseVar i t)]
          change (C t).card ≤ g
          have kl := control.levels
          omega
        have goodC := ((h.tests _ (erased_subface hs i) er).1 cg).1
        have subC : C t ⊆ ambient := ambient_realize er (within.trans old_in) h.alphabet_mem control.inside
        apply one_label_cost control i t (C t) subC goodC size sk
        rcases compat b hb i (hv ii) with all|sep
        · exact Or.inl all
        · refine Or.inr (sep.mono_right (Finset.union_subset (ho.trans Finset.subset_union_left) ?_))
          intro x hx
          obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a,Finset.mem_erase.mpr
            ⟨(Finset.mem_erase.mp ha).1,hv (Finset.mem_erase.mp ha).2⟩,h.alphabet_mem a (er ha)⟩)
      obtain ⟨x,hx,xo,xa,safe⟩ := pick_label old A f (alphabet i) n (control.alph_size i) T (subfaces F)
        (Finset.filter_subset ..) bad (Γ*n) (mul_nonneg control.cost_nonneg (Nat.cast_nonneg _)) cost room
      refine ⟨_,extend h i hi old_sub x hx xo xa ?_⟩
      intro t hs ii er out
      by_contra failed
      exact safe t (Finset.mem_filter.mpr ⟨hs,ii,er⟩) (Finset.mem_filter.mpr ⟨hx,out,failed⟩)
  obtain ⟨f,h⟩ := partialEmb Finset.univ
  exact ⟨f,fun i => h.alphabet_mem i (Finset.mem_univ _),fun i j eq => h.injectiveOn
    (Finset.mem_univ i) (Finset.mem_univ j) eq,fun i => h.off i (Finset.mem_univ _),
    fun t ht => h.tests t ht (Finset.subset_univ _)⟩


/-- Subfaces are bounded before the physical vertex classes are chosen. -/
theorem subfaces_card_le (F : Finset (NamedSet P V)) (k : ℕ) (uniform : ∀ b∈F, arity b = k) :
    (subfaces F).card ≤ F.card * 2^k := by
  apply Finset.card_biUnion_le_card_mul
  intro b hb
  rw [Finset.card_product,Finset.card_powerset,Finset.card_powerset,← Nat.pow_add]
  exact le_of_eq (congrArg (2^·) (uniform b hb))

omit [DecidableEq P] in
theorem card_realize (f : P→V) (t : NamedSet P V) (old : Finset V)
    (injective : Function.Injective f) (off : ∀ i, f i∉old) (inside : t.1⊆old) :
    (realize f t).card=arity t :=
  arity_eq (A:=t.2) injective.injOn (fun i _ => off i) (Finset.Subset.refl _) inside

omit [DecidableEq P] in
/-- Distinct named faces have distinct physical realizations in an injective
placement away from old vertices. The same argument works in rank one. -/
theorem realize_injOn (F : Finset (NamedSet P V)) (old : Finset V) (f : P → V)
    (old_sub : ∀ b∈F, b.1 ⊆ old) (inj : Function.Injective f) (off : ∀ i, f i ∉ old) :
    Set.InjOn (realize f) F := by
  intro b hb c hc eq
  have old_eq (b) (hb : b∈F) : realize f b ∩ old = b.1 := by
    ext v
    simp only [realize,Finset.mem_inter,Finset.mem_union,Finset.mem_image]
    refine ⟨?_,fun h => ⟨Or.inl h,old_sub b hb h⟩⟩
    rintro ⟨h|⟨i,_,rfl⟩,ho⟩
    · exact h
    · exact (off i ho).elim
  have mem (b) (hb : b∈F) (i) : f i ∈ realize f b ↔ i ∈ b.2 := by
    simp only [realize,Finset.mem_union,Finset.mem_image,inj.eq_iff,exists_eq_right]
    exact or_iff_right (fun h => off i (old_sub b hb h))
  apply Prod.ext
  · rw [← old_eq b hb,eq,old_eq c hc]
  · ext i
    rw [← mem b hb i,eq,mem c hc i]

omit [DecidableEq E] in
/-- Physical form of the placement checks. It applies to every physical query
in a new face and uses its actual cardinality, so it can discharge
`Prefix.replace`'s test on variable-using incidences. -/
theorem physical_checks (F : Finset (NamedSet P V)) (old : Finset V) (f : P → V)
    (good : Finset V → Prop) (face : E → Finset V) (W : Finset E) (forbidden : Finset (Finset V))
    (T : ℕ → ℝ) (g : ℕ) (old_sub : ∀ b∈F, b.1 ⊆ old)
    (inj : Function.Injective f) (off : ∀ i, f i ∉ old)
    (tests : ∀ t ∈ subfaces F, LegalSet good face W forbidden T g t (realize f t)) :
    ∀ b∈F, ∀ S⊆realize f b,
      (S.card ≤ g → good S ∧ (¬S ⊆ b.1 → ((through face W S).card:ℝ) < T S.card)) ∧
      (g < S.card → S ∉ forbidden ∧ S ∉ W.image face) := by
  classical
  intro b hb S sub
  let t : NamedSet P V := (S ∩ b.1,b.2.filter fun i => f i ∈ S)
  have ht : t ∈ subfaces F := mem_subfaces.mpr ⟨b,hb,Finset.inter_subset_right,Finset.filter_subset ..⟩
  have eq : realize f t = S := by
    ext v
    constructor
    · rintro h
      rcases Finset.mem_union.mp h with o|v
      · exact (Finset.mem_inter.mp o).1
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp v
        exact (Finset.mem_filter.mp hi).2
    · intro h
      rcases Finset.mem_union.mp (sub h) with o|v
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h,o⟩)
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp v
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hi,h⟩))
  have size : arity t = S.card := by
    rw [← eq]
    exact (arity_eq (A := t.2) inj.injOn (fun i _ => off i) (Finset.Subset.refl _)
      (Finset.inter_subset_right.trans (old_sub b hb))).symm
  have prop := tests t ht
  unfold LegalSet at prop
  rw [eq,size] at prop
  refine ⟨fun lo => ⟨(prop.1 lo).1,fun no => (prop.1 lo).2 ?_⟩,prop.2⟩
  by_contra! empty
  apply no
  rw [← eq,realize,empty]
  simp [t]

end DesignThresholds.Replacement
