module

public import DesignThresholds.ArmBudget
public import DesignThresholds.PhysicalDegrees
public import DesignThresholds.PartiteStars

@[expose] public section

/-! The complete, pre-generated union of all role samples and all unused or
used arm lists. Forgetting tags still gives independent physical indicators. -/
noncomputable section
open Classical
namespace DesignThresholds.ArmLists
open VariableBernoulli
variable {I B X S R : Type*} [DecidableEq I] [DecidableEq B] [DecidableEq R]

def physical : (R × B) ⊕ Bit I B → B := Sum.elim Prod.snd (fun a => a.2.1.2)

def sourceRate (pRole pArm : ℝ) : (R × B) ⊕ Bit I B → ℝ :=
  Sum.elim (fun _ => pRole) (fun _ => pArm)

/-- The tagged source law is the product of the original role experiment and
the original arm experiment. This identity applies to any history-dependent
function of the two retained arrays. -/
theorem independent_arrays {A J : Type*} [DecidableEq A] [DecidableEq J]
    (roles : Finset A) (arms : Finset J) (pRole pArm : ℝ) (g : Finset (Sum A J) → ℝ) :
    VariableBernoulli.expect (roles.disjSum arms) (Sum.elim (fun _ => pRole) (fun _ => pArm)) g =
    Bernoulli.expect roles pRole (fun R => Bernoulli.expect arms pArm (fun H => g (R.disjSum H))) := by
  have left (a : A) (R : Finset A) (H : Finset J) :
      (insert a R).disjSum H = insert (Sum.inl a) (R.disjSum H) := by
    ext (e | e) <;> simp
  have right (a : J) (H : Finset J) :
      ((insert a H).map (Function.Embedding.inr : J ↪ Sum A J)) =
        insert (Sum.inr a) (H.map Function.Embedding.inr) := Finset.map_insert ..
  induction roles using Finset.induction_on generalizing g with
  | empty =>
    simp only [Finset.empty_disjSum,Bernoulli.expect,Finset.powerset_empty,Finset.sum_singleton,
      Bernoulli.weight,Finset.card_empty,pow_zero,Finset.sdiff_empty,mul_one,one_mul]
    change VariableBernoulli.expect (arms.map Function.Embedding.inr) _ g =
      Bernoulli.expect arms pArm (fun H => g (H.map Function.Embedding.inr))
    induction arms using Finset.induction_on generalizing g with
    | empty => simp [VariableBernoulli.expect,VariableBernoulli.weight,Bernoulli.expect,Bernoulli.weight]
    | @insert a H fresh ih =>
      rw [right,VariableBernoulli.expect_insert (by simpa using fresh),Bernoulli.expect_insert fresh,ih,ih]
      simp [right]
  | @insert a R fresh ih =>
    rw [left,VariableBernoulli.expect_insert (by simpa using fresh),Bernoulli.expect_insert fresh,ih,ih]
    simp [left]

namespace Installation
variable (D : Installation I B X S)

def sources (roles : Finset (R × B)) (M L : ℕ) :=
  roles.disjSum (D.unread M L (fun _ => 0))

omit [DecidableEq R] in
theorem source_inside (roles : Finset (R × B)) (M L : ℕ) (T : Finset B)
    (roleIn : ∀ e ∈ roles, e.2 ∈ T) (armIn : ∀ e ∈ D.host, e.2 ∈ T) :
    ∀ e ∈ D.sources roles M L, physical e ∈ T := by
  rintro (⟨j,b⟩ | ⟨l,⟨i,b⟩,k⟩) he
  · exact roleIn _ (Finset.inl_mem_disjSum.mp he)
  · exact armIn _ (D.mem_unread.mp (Finset.inr_mem_disjSum.mp he)).2.1

omit [DecidableEq R] in
/-- A fixed physical block appears at most once per role and in at most
dML arm bits, since only its d boundary faces can request it. -/
theorem source_sum (roles : Finset (R × B)) (ids : Finset R) (bd : B → Finset I)
    (M L d : ℕ) {pRole pArm : ℝ} (rp : 0 ≤ pRole) (ap : 0 ≤ pArm)
    (roleIn : ∀ e ∈ roles, e.1 ∈ ids) (armIn : ∀ e ∈ D.host, e.1 ∈ bd e.2)
    {b : B} (width : (bd b).card ≤ d) :
    (∑ e ∈ D.sources roles M L, if physical e=b then sourceRate pRole pArm e else 0) ≤
      ids.card*pRole+(d:ℝ)*M*L*pArm := by
  let R₀ := roles.filter (fun e => e.2=b)
  let A₀ := (D.unread M L (fun _ => 0)).filter (fun e => e.2.1.2=b)
  have r : R₀.card ≤ ids.card := Finset.card_le_card_of_injOn Prod.fst
    (fun e he => roleIn e (Finset.mem_filter.mp he).1) (fun e he f hf h => Prod.ext h
      ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm))
  let coords := (Finset.range L) ×ˢ (bd b ×ˢ Finset.range M)
  have a : A₀.card ≤ coords.card := by
    apply Finset.card_le_card_of_injOn (fun e : Bit I B => (e.1,e.2.1.1,e.2.2))
    · rintro ⟨l,⟨i,t⟩,k⟩ he
      obtain ⟨mem,rfl⟩ := Finset.mem_filter.mp he
      obtain ⟨hl,host,_,hk⟩ := D.mem_unread.mp mem
      exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hl,
        Finset.mem_product.mpr ⟨armIn _ host,Finset.mem_range.mpr hk⟩⟩
    · rintro ⟨l,⟨i,t⟩,k⟩ h ⟨l',⟨i',t'⟩,k'⟩ h' eq
      obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj eq
      have ht := (Finset.mem_filter.mp h).2.trans (Finset.mem_filter.mp h').2.symm
      cases ht
      rfl
  have ac : A₀.card ≤ L*(d*M) := by
    apply a.trans
    simp only [coords,Finset.card_product,Finset.card_range]
    gcongr
  rw [sources,Finset.sum_disjSum]
  change (∑ e ∈ roles, if e.2=b then pRole else 0) +
    (∑ e ∈ D.unread M L (fun _ => 0), if e.2.1.2=b then pArm else 0) ≤ _
  simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  change (R₀.card:ℝ)*pRole + (A₀.card:ℝ)*pArm ≤ _
  have cost := mul_le_mul_of_nonneg_right (show (A₀.card:ℝ) ≤ L*((d:ℝ)*M) by exact_mod_cast ac) ap
  linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr r : (R₀.card:ℝ) ≤ ids.card) rp,cost]

/-- The exact joint role/arm product controls the degree of its full physical
union. Each face has at most n^s possible extending physical blocks. -/
theorem full_degree (roles : Finset (R × B)) (ids : Finset R) (T : Finset B) (bd : B → Finset I)
    (faces : Finset I) (star : I → Finset B) (M L d n s : ℕ) {pRole pArm z : ℝ}
    (rp : 0 ≤ pRole) (rp' : pRole ≤ 1) (ap : 0 ≤ pArm) (ap' : pArm ≤ 1)
    (roleIn : ∀ e ∈ roles, e.1 ∈ ids ∧ e.2 ∈ T) (armIn : ∀ e ∈ D.host, e.1 ∈ bd e.2 ∧ e.2 ∈ T)
    (width : ∀ b ∈ T, (bd b).card ≤ d) (stars : ∀ f ∈ faces, (star f).card ≤ n^s) :
    VariableBernoulli.prob (D.sources roles M L) (sourceRate pRole pArm) (fun H => ∃ f ∈ faces,
      z ≤ (((H.image physical)∩star f).card:ℝ)) ≤ faces.card*Real.exp
      ((Real.exp 1-1)*((n:ℝ)^s*(ids.card*pRole+(d:ℝ)*M*L*pArm))-z) := by
  apply physical_degree_tail (D.sources roles M L) T physical (sourceRate pRole pArm)
    (D.source_inside roles M L T (fun _ he => (roleIn _ he).2) (fun _ he => (armIn _ he).2))
    (fun e _ => by cases e <;> assumption) (fun e _ => by cases e <;> assumption)
  intro f hf
  let k := ids.card*pRole+(d:ℝ)*M*L*pArm
  calc
    _ ≤ ∑ _b ∈ T.filter (·∈star f), k := Finset.sum_le_sum (fun b hb =>
      D.source_sum roles ids bd M L d rp ap (fun _ he => (roleIn _ he).1) (fun _ he => (armIn _ he).1)
        (width b (Finset.mem_filter.mp hb).1))
    _ = (T.filter (·∈star f)).card*k := by simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by dsimp [k]; positivity)
      apply Nat.cast_le.mpr (Finset.card_le_card (show T.filter (·∈star f) ⊆ star f from
        fun _ h => (Finset.mem_filter.mp h).2)) |>.trans
      exact_mod_cast stars f hf

/-- Joint law before and after projecting the two original, independent
experiments to their complete physical union. The arm sample includes the
bundles of every face and every uninspected trial. -/
theorem full_union_law (roles : Finset (R × B)) (M L : ℕ) (T : Finset B)
    (pRole pArm : ℝ) (f : Finset B → ℝ)
    (roleIn : ∀ e ∈ roles, e.2 ∈ T) (armIn : ∀ e ∈ D.host, e.2 ∈ T) :
    Bernoulli.expect roles pRole (fun H => Bernoulli.expect (D.unread M L (fun _ => 0)) pArm
      (fun K => f (H.image Prod.snd ∪ K.image (fun e => e.2.1.2)))) =
      VariableBernoulli.expect T (unionRate (D.sources roles M L) physical (sourceRate pRole pArm)) f := by
  have proj (H : Finset (R × B)) (K : Finset (Bit I B)) :
      (H.disjSum K).image physical = H.image Prod.snd ∪ K.image (fun e => e.2.1.2) := by
    ext x
    simp only [Finset.mem_image,Finset.mem_union,Finset.mem_disjSum]
    constructor
    · rintro ⟨e,(⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩),h⟩
      · exact Or.inl ⟨a,ha,h⟩
      · exact Or.inr ⟨a,ha,h⟩
    · rintro (⟨a,ha,h⟩ | ⟨a,ha,h⟩)
      · exact ⟨_,Or.inl ⟨a,ha,rfl⟩,h⟩
      · exact ⟨_,Or.inr ⟨a,ha,rfl⟩,h⟩
  have joint := independent_arrays roles (D.unread M L (fun _ => 0)) pRole pArm
    (fun H => f (H.image physical))
  simp only [proj] at joint
  exact joint.symm.trans (expect_physical_union _ T physical (D.source_inside roles M L T roleIn armIn) _ f)

end Installation
end DesignThresholds.ArmLists
