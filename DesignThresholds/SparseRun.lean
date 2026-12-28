module

public import DesignThresholds.SparseStageOld
public import DesignThresholds.SparseParent
public import DesignThresholds.EmptyLinks

@[expose] public section

/-! Successively install the two-sided link corrections and the dense parent
list. All lists are chosen before the signed target. -/
noncomputable section
namespace DesignThresholds.PartiteList
open Finset
open scoped Classical
variable {ι V F : Type} [Fintype ι] [Fintype V] [Fintype F] [Nonempty V]

def encodedRows (S : Finset ι) (p : V→V) (C : Rows ι V ℕ) : Rows ι (StageAlphabet V F) ℕ :=
  pushRows (fun j => (stageLabel S j : V → StageAlphabet V F)) (pushRows (maskFold S p) C)

def StageOld (r : ℕ) (S : Finset ι) (C : Rows ι V ℕ) (L : (ι→StageAlphabet V F)→ℕ) :=
  ∀ (T : Finset ι), r≤T.card → ∀ v : ι→V, project T L (fun j => .inl (v j.val)) ≤
    if T.card=r ∧ Disjoint S T then C T (fun j => v j.val) else 0

structure StageLists (s : ℕ) (S : Finset ι) (i : ι) (p : V→V) (C : Rows ι V ℕ)
    (aR aH bR bH : ℝ) where
  lists : V → (Other i→V⊕F)→ℕ
  valid : ∀ a, SparseList s (linkRows i a (pushRows (maskFold S p) C)) (lists a) aR aH
  omittedR : ∀ T : Finset (Other i), T.card=s → ∀ v, ((∑ a, project T (lists a) v:ℕ):ℝ) ≤ bR
  omittedH : ∀ T : Finset (Other i), T.card=s+1 → ∀ v, ((∑ a, project T (lists a) v:ℕ):ℝ) ≤ bH

omit [Fintype ι] [Fintype F] [Nonempty V] in
theorem stage_fibers (S : Finset ι) (i : ι) (out : i∉S) (p : V→V) (b : ℕ)
    (fib : ∀ a, (univ.filter (p · = a)).card ≤ b) (w : StageAlphabet V F) :
    (@Finset.filter V (fun v => stageParent p (stageLabel S i v) = w) (fun _ => Classical.propDecidable _) univ).card ≤ b := by
  rcases w with x | (x|x)
  · simp [stageLabel,out,stageParent]
  · simpa [stageLabel,out,stageParent] using fib x
  · simp [stageLabel,out,stageParent]

omit [Nonempty V] in
theorem physical_pair_fills (s : ℕ) (S : Finset ι) (i : ι) (out : i∉S) (p : V→V) (C : Rows ι V ℕ)
    (L : V→(Other i→V⊕F)→ℕ) {R H : ℝ}
    (valid : ∀ a, SparseList s (linkRows i a (pushRows (maskFold S p) C)) (L a) R H)
    (later : (ι→StageAlphabet V F)→ℕ) (good : Fills (s+1) (encodedRows (insert i S) p C) later) :
    Fills (s+1) (encodedRows S p C) (physicalPair S i p L+later) := by
  apply embedded_step i (stageLabel S) (stageLabel (insert i S)) p _ (encoded_parent S i out p)
    (encoded_other S i) _ _ _ later
  · unfold encodedRows at good
    rwa [fold_insert S p i out]
  · intro a
    have installed := embed_fills (fun j : Other i => stageEmbedding (F := F) S j.val) _ _ (valid a).fills
    rw [push_comp] at installed
    exact installed

theorem sparse_run (s b : ℕ) (p : V→V) (fib : ∀ a, (univ.filter (p · = a)).card ≤ b)
    (C : Rows ι V ℕ) {aR aH bR bH tR tH : ℝ} (ar : 0≤aR) (ah : 0≤aH) (br : 0≤bR) (bh : 0≤bH)
    (steps : ∀ S : Finset ι, ∀ i∉S, Nonempty (StageLists (F := F) s S i p C aR aH bR bH))
    (P : (ι→StageAlphabet V F)→ℕ) (pf : Fills (s+1) (encodedRows univ p C) P)
    (pr : ListDegree s P tR) (ph : ListDegree (s+1) P tH)
    (pz : ∀ S : Finset ι, S.Nonempty → ∀ u : S→V,project S P (fun j => .inl (u j))=0) :
    ∃ L : (ι→StageAlphabet V F)→ℕ, SparseList (s+1) C L
      (Fintype.card ι*((1+(b:ℝ))*aR+2*bR)+tR)
      (Fintype.card ι*((1+(b:ℝ))*aH+2*bH)+tH) := by
  letI : DecidableEq (StageAlphabet V F) := Classical.decEq _
  let stepR := (1+(b:ℝ))*aR+2*bR
  let stepH := (1+(b:ℝ))*aH+2*bH
  have run (S : Finset ι) : ∃ L : (ι→StageAlphabet V F)→ℕ,
      Fills (s+1) (encodedRows S p C) L ∧ ListDegree s L (Sᶜ.card*stepR+tR) ∧
      ListDegree (s+1) L (Sᶜ.card*stepH+tH) ∧ StageOld (s+1) S C L := by
    generalize eq : Sᶜ.card=d
    induction d using Nat.strong_induction_on generalizing S with
    | ind d ih =>
      rw [←eq]
      by_cases done : S=univ
      · subst S
        refine ⟨P,pf,by simpa using pr,by simpa using ph,fun T ge v => ?_⟩
        rw [pz _ (card_pos.mp (by omega))]; exact Nat.zero_le _
      · obtain ⟨i,_,out⟩ := not_subset.mp (show ¬(univ : Finset ι)⊆S from fun sub => done (eq_univ_of_forall (fun j => sub (mem_univ j))))
        obtain ⟨z⟩ := steps S i out
        let A := physicalPair S i p z.lists
        have sumCard : (insert i S)ᶜ.card+1 = Sᶜ.card := by
          rw [card_compl,card_compl,card_insert_of_notMem out]
          have lt : S.card<Fintype.card ι := card_lt_card (ssubset_univ_iff.mpr done)
          omega
        obtain ⟨L,fill,ridge,peak,old⟩ := ih (insert i S)ᶜ.card (by omega) (insert i S) rfl
        have price {k : ℕ} {on off per t : ℝ} (calcPer : per=(1+(b:ℝ))*on+2*off) (nn : 0≤on) (pp : 0≤off)
            (indiv : ∀ a (T : Finset (Other i)),T.card+1=k → ∀ u, ((project T (z.lists a) u:ℕ):ℝ)≤on)
            (agg : ∀ T : Finset (Other i),T.card=k → ∀ u, ((∑ a, project T (z.lists a) u:ℕ):ℝ)≤off)
            (later : ListDegree k L ((insert i S)ᶜ.card*per+t)) : ListDegree k (A+L) (Sᶜ.card*per+t) := by
          intro T ht u
          have current := pair_degree i (stageLabel S i) (stageParent p) (fun j => stageEmbedding S j.val)
            z.lists (b := b) nn pp (stage_fibers (F := F) S i out p b fib) indiv agg T ht u
          change ((project T A u:ℕ):ℝ)≤_ at current
          have endBound := later T ht u
          rw [project_add,Nat.cast_add,←sumCard,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
          rw [←calcPer] at current
          linarith only [current,endBound]
        refine ⟨A+L,physical_pair_fills s S i out p C z.lists z.valid L fill,
          price rfl ar br (fun a T ht => (z.valid a).ridge_bound T (by omega)) z.omittedR ridge,
          price rfl ah bh (fun a T ht => (z.valid a).face_bound T (by omega)) z.omittedH peak,?_⟩
        intro T ht v
        rw [project_add]
        have first := physical_original s S i out p C z.lists z.valid T ht v
        have next := old T ht v
        have dis : Disjoint (insert i S) T ↔ i∉T ∧ Disjoint S T := disjoint_insert_left
        simp only [dis] at next
        change project T A (fun j => .inl (v j.val)) ≤ _ at first
        by_cases h₁ : T.card=s+1 <;> by_cases h₂ : i∈T <;> by_cases h₃ : Disjoint S T <;>
          simp [h₁,h₂,h₃] at first next ⊢ <;> omega
  obtain ⟨L,fill,ridge,peak,old⟩ := run ∅
  have same : encodedRows (F := F) ∅ p C=pushRows (fun _ => Sum.inl) C := by
    unfold encodedRows
    rw [push_comp]
    congr 1
  rw [same] at fill
  refine ⟨L,fill,by simpa [stepR] using ridge,by simpa [stepH] using peak,?_,?_⟩
  · intro T ht u
    let v := PartiteList.full T u
    have h := old T ht.ge v
    simpa [ht,v,PartiteList.full_eq] using h
  · intro T ht u
    let v := PartiteList.full T u
    have h := old T ht.le v
    simpa [ht.ne',v,PartiteList.full_eq] using h

end DesignThresholds.PartiteList
