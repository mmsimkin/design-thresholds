module

public import DesignThresholds.PivotBudget
public import DesignThresholds.DeletedExtensions

@[expose] public section

/-! Clean extensions and residual demand defects at an ordinary pivot. -/
noncomputable section
open scoped Classical
namespace DesignThresholds.Precover
open Finset

variable {n r : ℕ}

/-- The subfaces tested at a pivot and the processed pivots it must avoid. -/
def Clean (O : Set (Finset (Fin n))) (r : ℕ) (past : Finset (Finset (Fin n)))
    (S : Finset (Fin n)) : Prop :=
  (∀ I⊆S, I.card<r → I∈O) ∧ Cascade.Survives past S

theorem Clean.down {O : Set (Finset (Fin n))} {past : Finset (Finset (Fin n))} {S T}
    (h : Clean O r past S) (sub : T⊆S) : Clean O r past T :=
  ⟨fun I hI => h.1 I (hI.trans sub),fun I hI contained => h.2 I hI (contained.trans sub)⟩

theorem clean_pivot {O D : Set (Finset (Fin n))} {damaged past : Finset (Finset (Fin n))}
    (sub : D⊆O) (height : ∀ Z∈D, Z.card<r) (rank : damaged⊆ordinary n r)
    (good : ∀ S∈damaged, Robust.GoodFace D S) {S} (pivot : S∈pivots O D damaged)
    (prior : past⊆pivots O D damaged) (fresh : S∉past) : Clean O r past S := by
  constructor
  · intro I part small
    rcases eq_or_ne I S with rfl|ne
    · rcases mem_union.mp pivot with low|top
      · exact (mem_filter.mp low).2.1
      · exact (small.ne (mem_ordinary.mp (rank top))).elim
    · exact sub (pivot_proper good pivot I (Finset.ssubset_iff_subset_ne.mpr ⟨part,ne⟩))
  · intro I hI part
    exact fresh ((pivot_antichain height rank good (prior hI) pivot part) ▸ hI)

/-- Testing the old complex and every previous pivot costs at most
2^|Z| times the sum of their respective one-vertex error bounds. -/
theorem unclean_extensions {O : Set (Finset (Fin n))} {past : Finset (Finset (Fin n))}
    {Z : Finset (Fin n)} (clean : Clean O r past Z) (size : Z.card<r)
    {b p : ℝ} (hb : 0≤b)
    (missing : ∀ C∈O, C.card+1<r → ((Robust.missing O (ordinary n) C univ).card:ℝ)≤b)
    (ridge : ∀ C : Finset (Fin n), (degree (past.filter (fun T => T.card=C.card+1)) C:ℝ)≤p) :
    (((univ \ Z).filter (fun v => ¬ Clean O r past (insert v Z))).card:ℝ) ≤ 2^Z.card*(b+p) := by
  classical
  let holes := univ.filter (fun I : Finset (Fin n) => I.card<r ∧ I∉O)
  have iff (T : Finset (Fin n)) : Clean O r past T ↔ Cascade.Survives (holes∪past) T := by
    constructor
    · intro yes I hi sub
      rcases mem_union.mp hi with h|h
      · exact (mem_filter.mp h).2.2 (yes.1 I sub (mem_filter.mp h).2.1)
      · exact yes.2 I h sub
    · intro h
      refine ⟨?_,fun I hI => h I (mem_union_right _ hI)⟩
      intro I sub sz
      by_contra no
      exact h I (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,sz,no⟩)) sub
  have bound (C : Finset (Fin n)) (hC : C⊆Z) :
      ((holes.filter (fun T => T.card=C.card+1 ∧ C⊆T)).card:ℝ)≤b := by
    by_cases extend : C.card+1<r
    · have part : holes.filter (fun T => T.card=C.card+1 ∧ C⊆T) ⊆
          (((ordinary n (C.card+1)).filter (·∉O)).filter (C⊆·)) := by
        intro T hT
        obtain ⟨h,sz,sub⟩ := mem_filter.mp hT
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_ordinary.mpr sz,(mem_filter.mp h).2.2⟩,sub⟩
      apply (Nat.cast_le.mpr (card_le_card part)).trans
      rw [←degree,extension_degree C (·∉O)]
      have eq : (univ.filter (fun v => v∉C ∧ insert v C∉O)) = Robust.missing O (ordinary n) C univ := by
        ext v
        simp only [Robust.missing,mem_filter,mem_univ,true_and,mem_ordinary]
        exact ⟨fun h => ⟨h.1,card_insert_of_notMem h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
      rw [eq]
      exact missing C (clean.1 C hC ((card_le_card hC).trans_lt size)) extend
    · have none : holes.filter (fun T => T.card=C.card+1 ∧ C⊆T)=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro T hT
        obtain ⟨hi,sz,_⟩ := mem_filter.mp hT
        exact extend (sz ▸ (mem_filter.mp hi).2.1)
      simpa [none] using hb
  have counts (C : Finset (Fin n)) (hC : C⊆Z) :
      (((holes∪past).filter (fun T => T.card=C.card+1 ∧ C⊆T)).card:ℝ)≤b+p := by
    rw [filter_union]
    have eq : past.filter (fun T => T.card=C.card+1 ∧ C⊆T) =
        (past.filter (fun T => T.card=C.card+1)).filter (C⊆·) := by ext; simp [and_assoc]
    rw [eq]
    apply le_trans _ (add_le_add (bound C hC) (ridge C))
    exact_mod_cast card_union_le ..
  have est := Cascade.deleted_extension_bound (holes∪past) Z univ ((iff Z).mp clean) counts
  apply le_trans _ est
  apply Nat.cast_le.mpr (card_le_card ?_)
  intro v hv
  obtain ⟨inL,bad⟩ := mem_filter.mp hv
  refine mem_filter.mpr ⟨inL,?_⟩
  by_contra! h
  exact bad ((iff _).mpr h)

/-- A change at an r-face requires an actual chosen block through that face.
Each block through a ridge contributes at most choose(q,r) distinct changed faces. -/
theorem residual_defects {V : Type*} [DecidableEq V] {q r lam : ℕ}
    (F A : Finset (Finset V)) (rank : ∀ Q∈A,Q.card=q)
    (faces : ∀ e∈F,e.card=r) (m : Finset V→ℕ) (R : Finset V) :
    degree (F.filter (fun e => m e-degree A e ≠ lam)) R ≤
      degree (F.filter (fun e => m e ≠ lam)) R + degree A R*q.choose r := by
  classical
  let initial := (F.filter (fun e => m e≠lam)).filter (R⊆·)
  let hits := A.filter (R⊆·)
  have sub : (F.filter (fun e => m e-degree A e≠lam)).filter (R⊆·) ⊆
      initial ∪ hits.biUnion (powersetCard r) := by
    intro e he
    obtain ⟨fe,incident⟩ := mem_filter.mp he
    obtain ⟨inF,changed⟩ := mem_filter.mp fe
    by_cases defect : m e≠lam
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨inF,defect⟩,incident⟩)
    · have pos : 0<degree A e := by
        by_contra! no
        exact changed (by rw [Nat.eq_zero_of_le_zero no,Nat.sub_zero]; exact not_ne_iff.mp defect)
      obtain ⟨Q,hQ⟩ := card_pos.mp pos
      obtain ⟨inA,inside⟩ := mem_filter.mp hQ
      exact mem_union_right _ (mem_biUnion.mpr ⟨Q,mem_filter.mpr ⟨inA,incident.trans inside⟩,
        mem_powersetCard.mpr ⟨inside,faces e inF⟩⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left
    (card_biUnion_le_card_mul _ _ _ (fun Q hQ => by simp [card_powersetCard,rank Q (mem_filter.mp hQ).1])) _))

/-- Local defects in the original good complex after the chosen physical packing. -/
theorem clean_residual_defects {q lam : ℕ} (O : Set (Finset (Fin n))) (A : Finset (Finset (Fin n)))
    (blocks : A⊆ordinary n q) (m : Finset (Fin n)→ℕ) (R : Finset (Fin n)) {b l : ℝ}
    (initial : (degree (Robust.defects O (ordinary n r) m lam) R:ℝ)≤b)
    (load : (degree A R:ℝ)≤l) :
    (degree (Robust.defects O (ordinary n r) (fun e => m e-degree A e) lam) R:ℝ) ≤
      b+l*q.choose r := by
  classical
  let F := (ordinary n r).filter (Robust.GoodFace O)
  have defect (m' : Finset (Fin n)→ℕ) :
      Robust.defects O (ordinary n r) m' lam=F.filter (fun e => m' e≠lam) := by
    ext e
    simp [Robust.defects,F,and_assoc]
  rw [defect] at initial ⊢
  have h := residual_defects F A (fun Q hQ => mem_ordinary.mp (blocks hQ))
    (fun e he => mem_ordinary.mp (mem_filter.mp he).1) m R (lam:=lam)
  exact (Nat.cast_le (α:=ℝ).mpr h).trans (by push_cast; gcongr)

end DesignThresholds.Precover
