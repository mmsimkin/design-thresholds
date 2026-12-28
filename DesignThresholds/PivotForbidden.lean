module

public import DesignThresholds.PivotObstacles
public import DesignThresholds.InitialHoles

@[expose] public section

/-! Actual exclusions on physical blocks through a pivot. The positivity test
gives zero forbidden degree at each zero-demand link face. -/
noncomputable section
open scoped Classical
namespace DesignThresholds.Precover
open Finset
variable {n : ℕ}

/-- Data that change at an ordinary pivot, together with the fixed original
prohibitions and the side faces which must be protected. -/
structure Restrictions (n : ℕ) where
  original : Finset (Finset (Fin n))
  used : Finset (Finset (Fin n))
  past : Finset (Finset (Fin n))
  special : Finset (Finset (Fin n))

namespace Restrictions
variable (F : Restrictions n)

def rejects (O : Set (Finset (Fin n))) (r lam : ℕ) (γ : ℝ) (m : Finset (Fin n)→ℕ)
    (S Q : Finset (Fin n)) : Prop :=
  Q∈F.original ∨ Q∈F.used ∨ (∃ P∈F.past,P⊆Q) ∨
    (∃ T∈saturated r γ F.used, T⊆Q ∧ Clean O r F.past T ∧ r<(S∪T).card) ∨
    ∃ e∈Q.powersetCard r, ¬S⊆e ∧ (m e≠lam ∨ e∈F.special)

def forbidden (O : Set (Finset (Fin n))) (q r lam : ℕ) (γ : ℝ) (m : Finset (Fin n)→ℕ)
    (S : Finset (Fin n)) :=
  (star (ordinary n q) S).filter (fun Q =>
    (∀ e∈Q.powersetCard r, S⊆e → m e≠0) ∧ F.rejects O r lam γ m S Q)

theorem zero_degree (O : Set (Finset (Fin n))) {q r lam : ℕ} (γ : ℝ)
    (m : Finset (Fin n)→ℕ) {S E : Finset (Fin n)} (rank : E.card=r) (through : S⊆E) (zero : m E=0) :
    degree (F.forbidden O q r lam γ m S) E=0 := by
  apply card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
  intro Q hQ
  obtain ⟨inB,inside⟩ := mem_filter.mp hQ
  exact (mem_filter.mp inB).2.1 E (mem_powersetCard.mpr ⟨inside,rank⟩) through zero

private def cleanDefects (O : Set (Finset (Fin n))) (r lam : ℕ) (m : Finset (Fin n)→ℕ) :=
  (ordinary n r).filter (fun E => Clean O r F.past E ∧ m E≠lam)

private def records (O : Set (Finset (Fin n))) (r lam : ℕ) (m : Finset (Fin n)→ℕ) :=
  F.past ∪ Cascade.initialHoles (ordinary n) O r ∪ (F.cleanDefects O r lam m ∪ F.special)

private theorem records_rank {r lam : ℕ} (O : Set (Finset (Fin n))) (m : Finset (Fin n)→ℕ)
    (pr : ∀ P∈F.past,P.card≤r) (sp : F.special⊆ordinary n r) :
    ∀ P∈F.records O r lam m,P.card≤r := by
  intro P hP
  rcases mem_union.mp hP with h|h
  · rcases mem_union.mp h with h|h
    · exact pr _ h
    · exact (mem_filter.mp h).2.1.le
  · rcases mem_union.mp h with h|h
    · exact (mem_ordinary.mp (mem_filter.mp h).1).le
    · exact (mem_ordinary.mp (sp h)).le

private theorem grade_union (X Y : Finset (Finset (Fin n))) (C : Finset (Fin n)) :
    degree ((X∪Y).filter (fun R => R.card=C.card+1)) C ≤
      degree (X.filter (fun R => R.card=C.card+1)) C + degree (Y.filter (fun R => R.card=C.card+1)) C := by
  simp only [degree,filter_union]
  exact card_union_le ..

private theorem sparse_records {O : Set (Finset (Fin n))} {q r lam : ℕ} {γ η d z : ℝ} (hγ : 0≤γ)
    {m₀ : Finset (Fin n)→ℕ} (data : Robust.Instance (ordinary n) {univ} q r lam n γ O m₀ F.original)
    (m : Finset (Fin n)→ℕ) (hd : 0≤d) (hz : 0≤z) (sp : F.special⊆ordinary n r)
    (prior : ∀ C : Finset (Fin n), (degree (F.past.filter (fun P => P.card=C.card+1)) C:ℝ)≤η*n)
    (sparse : ∀ C : Finset (Fin n), C.card+1=r → (degree F.special C:ℝ)≤z*n)
    (defects : ∀ C : Finset (Fin n), C.card+1=r → Clean O r F.past C →
      (degree (Robust.defects O (ordinary n r) m lam) C:ℝ)≤d*n)
    (C : Finset (Fin n)) :
    (degree ((F.records O r lam m).filter (fun P => P.card=C.card+1)) C:ℝ) ≤ (η+γ+d+z)*n := by
  classical
  let low := Cascade.initialHoles (ordinary n) O r
  let bad := F.cleanDefects O r lam m
  let degreeAt (X : Finset (Finset (Fin n))) := degree (X.filter (fun P => P.card=C.card+1)) C
  have lowBound : (degreeAt low:ℝ) ≤ γ*n := by
    have cap := Cascade.initial_hole_load data (fun v => ⟨univ,mem_singleton_self _,mem_univ v⟩) hγ C
    have eq : (low.filter (fun P => P.card=C.card+1)).filter (C⊆·) =
        low.filter (fun P => P.card=C.card+1 ∧ C⊆P) := by ext P; simp [and_assoc]
    simpa [degreeAt,degree,eq,low] using cap
  have emptyGrade (X) (rank : ∀ E∈X,E.card=r) (nr : C.card+1≠r) : degreeAt X=0 := by
    apply card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
    intro E he
    obtain ⟨mem,_⟩ := mem_filter.mp he
    obtain ⟨inX,sz⟩ := mem_filter.mp mem
    exact nr (sz.symm.trans (rank E inX))
  have zBound : (degreeAt F.special:ℝ) ≤ z*n := by
    by_cases sr : C.card+1=r
    · exact (Nat.cast_le.mpr (degree_mono (filter_subset ..) C)).trans (sparse C sr)
    · rw [emptyGrade _ (fun E hE => mem_ordinary.mp (sp hE)) sr,Nat.cast_zero]
      positivity
  have dBound : (degreeAt bad:ℝ) ≤ d*n := by
    by_cases sr : C.card+1=r
    · by_cases clean : Clean O r F.past C
      · apply (Nat.cast_le.mpr (degree_mono (H':=Robust.defects O (ordinary n r) m lam) ?_ C)).trans (defects C sr clean)
        intro E he
        obtain ⟨he,_⟩ := mem_filter.mp he
        obtain ⟨rk,cleanE,wrong⟩ := mem_filter.mp he
        refine mem_filter.mpr ⟨rk,?_,wrong⟩
        exact fun T ht => cleanE.1 T ht.subset ((card_lt_card ht).trans_eq (mem_ordinary.mp rk))
      · have none : degreeAt bad=0 := by
          apply card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
          intro E he
          obtain ⟨m,sub⟩ := mem_filter.mp he
          exact clean ((mem_filter.mp (mem_filter.mp m).1).2.1.down sub)
        rw [none,Nat.cast_zero]
        positivity
    · rw [emptyGrade bad (fun E hE => mem_ordinary.mp (mem_filter.mp hE).1) sr,Nat.cast_zero]
      positivity
  have both (X Y) : (degreeAt (X∪Y):ℝ)≤degreeAt X+degreeAt Y := by exact_mod_cast grade_union X Y C
  change (degreeAt ((F.past∪low)∪(bad∪F.special)):ℝ)≤_
  exact (both _ _).trans ((add_le_add (both _ _) (both _ _)).trans
    ((add_le_add (add_le_add (prior C) lowBound) (add_le_add dBound zBound)).trans_eq (by ring)))

private theorem dirty_record {O : Set (Finset (Fin n))} {r lam : ℕ} {m : Finset (Fin n)→ℕ}
    {e : Finset (Fin n)} (dirty : ¬ Clean O r F.past e) :
    ∃ R∈F.records O r lam m, R⊆e ∧ (R∈F.past ∨ R∈Cascade.initialHoles (ordinary n) O r) := by
  by_cases prior : Cascade.Survives F.past e
  · have missing : ∃ T⊆e,T.card<r ∧ T∉O := by
      by_contra! none
      exact dirty ⟨none,prior⟩
    obtain ⟨T,part,sz,no⟩ := missing
    obtain ⟨R,sub,miss,good⟩ := Cascade.minimal_hole O no
    have h : R∈Cascade.initialHoles (ordinary n) O r :=
      mem_filter.mpr ⟨mem_univ _,(card_le_card sub).trans_lt sz,mem_ordinary.mpr rfl,miss,good⟩
    exact ⟨R,mem_union_left _ (mem_union_right _ h),sub.trans part,Or.inr h⟩
  · obtain ⟨R,mem,sub⟩ : ∃ R∈F.past,R⊆e := by simpa [Cascade.Survives] using prior
    exact ⟨R,mem_union_left _ (mem_union_left _ mem),sub,Or.inl mem⟩

private theorem cover {q r lam : ℕ} {O : Set (Finset (Fin n))} {γ : ℝ} {m : Finset (Fin n)→ℕ}
    {S E : Finset (Fin n)} (er : E.card=r) (se : S⊆E) (clean : Clean O r F.past E) :
    star (F.forbidden O q r lam γ m S) E ⊆ (star F.original E ∪ star F.used E) ∪
      (obstructed q E (F.records O r lam m) ∪ obstructed q E (saturated r γ F.used)) := by
  intro Q hQ
  obtain ⟨inB,through⟩ := mem_filter.mp hQ
  obtain ⟨legal,_,why⟩ := mem_filter.mp inB
  have root : Q∈star (ordinary n q) E := mem_filter.mpr ⟨(mem_filter.mp legal).1,through⟩
  rcases why with orig|old|⟨P,hP,hit⟩|⟨T,full,hit,_,big⟩|⟨e,rank,side,injury⟩
  · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨orig,through⟩))
  · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨old,through⟩))
  · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨root,P,
      mem_union_left _ (mem_union_left _ hP),hit,clean.2 P hP⟩))
  · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨root,T,full,hit,fun sub =>
      big.not_ge ((card_le_card (union_subset se sub)).trans_eq er)⟩))
  · obtain ⟨inside,sz⟩ := mem_powersetCard.mp rank
    have out : ¬e⊆E := fun sub => side ((eq_of_subset_of_card_le sub (er.trans sz.symm).le) ▸ se)
    apply mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨root,?_⟩))
    rcases injury with depleted|marked
    · by_cases ok : Clean O r F.past e
      · exact ⟨e,mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_ordinary.mpr sz,ok,depleted⟩)),inside,out⟩
      · obtain ⟨R,record,part,why⟩ := F.dirty_record (lam:=lam) (m:=m) ok
        refine ⟨R,record,part.trans inside,?_⟩
        rcases why with past|hole
        · exact clean.2 R past
        · exact fun h => (mem_filter.mp hole).2.2.2.1 (clean.1 R h (mem_filter.mp hole).2.1)
    · exact ⟨e,mem_union_right _ (mem_union_right _ marked),inside,out⟩

/-- Degree through an actual clean positive face, with all additive constants
specified and chosen independently of the current history. -/
theorem forbidden_degree {O : Set (Finset (Fin n))} {q r lam : ℕ} {γ η d z : ℝ}
    (hγ : 0<γ) (unit : γ≤1) (hη : 0≤η) (hd : 0≤d) (hz : 0≤z) (hn : 0<n)
    {m₀ : Finset (Fin n)→ℕ} (data : Robust.Instance (ordinary n) {univ} q r lam n γ O m₀ F.original)
    (m : Finset (Fin n)→ℕ) (sp : F.special⊆ordinary n r) (pr : ∀ P∈F.past,P.card≤r)
    (prior : ∀ C : Finset (Fin n), (degree (F.past.filter (fun P => P.card=C.card+1)) C:ℝ)≤η*n)
    (sparse : ∀ C : Finset (Fin n), C.card+1=r → (degree F.special C:ℝ)≤z*n)
    (defects : ∀ C : Finset (Fin n), C.card+1=r → Clean O r F.past C →
      (degree (Robust.defects O (ordinary n r) m lam) C:ℝ)≤d*n)
    (blocks : F.used⊆ordinary n q) (fit : ∀ E∈ordinary n r, degree F.used E≤lam)
    (budget : ∀ T : Finset (Fin n), T.card<r → Clean O r F.past T →
      (degree F.used T:ℝ)≤(γ*n)^(r-T.card))
    {S E : Finset (Fin n)} (er : E.card=r) (se : S⊆E) (clean : Clean O r F.past E) :
    (degree (F.forbidden O q r lam γ m S) E:ℝ) ≤ lam +
      (γ+(r+1:ℕ)*(2:ℝ)^r*((η+γ+d+z)+2*(2:ℝ)^q*γ))*(n:ℝ)^(q-r) := by
  have eqn := F.cover (q:=q) (lam:=lam) (γ:=γ) (m:=m) er se clean
  have size := (card_le_card eqn).trans ((card_union_le ..).trans (Nat.add_le_add (card_union_le ..) (card_union_le ..)))
  have first := data.forbidden_degree E (mem_ordinary.mpr er)
  have second := Nat.cast_le (α:=ℝ).mpr (fit E (mem_ordinary.mpr er))
  have third := sparse_obstruction (q:=q) E (F.records O r lam m) (F.records_rank O m pr sp)
    (add_nonneg (add_nonneg (add_nonneg hη hγ.le) hd) hz) (F.sparse_records hγ.le data m hd hz sp prior sparse defects)
  rw [er] at third
  have fourth := saturated_obstruction F.used blocks E er hγ unit hn (fun T sub below => budget T below (clean.down sub))
  apply (Nat.cast_le (α:=ℝ).mpr size).trans
  push_cast
  apply (add_le_add (add_le_add first second) (add_le_add third fourth)).trans_eq
  push_cast
  ring

end Restrictions
end DesignThresholds.Precover
