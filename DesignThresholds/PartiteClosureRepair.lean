module

public import DesignThresholds.PartiteClosingArchive
public import DesignThresholds.PartiteLowerService
public import DesignThresholds.PartiteClosedPreparation

@[expose] public section

/-! Lower-host inputs for a physical partite repair. The available
one-extension budget is taken in each missing part, including the empty
site. Closing the upper deletion rule also bounds all live forbidden ridges. -/
noncomputable section
namespace DesignThresholds.ReservePattern.PartiteDamage
open Finset Cascade Bulk.Partite PartiteLift
open scoped Classical
variable {q h n lam : ℕ} {R T : Finset (Physical q n)} {G : Set (Physical q n)}
variable {m : Physical q n→ℕ} {Z : Finset (Physical q n)} {ζ κ χ η δ : ℝ}
variable {D : PartiteDamage q h n} {overloaded : Physical q n→Prop}

theorem initial_good (host : Robust.Instance (partite q n) (Robust.partClasses q n) q (h+1) lam n ζ G m Z) :
    terminalGood (h+1) (initialHoles (partite q n) G (h+1))=G := by
  ext S
  constructor
  · rintro ⟨rank,legal,live⟩
    exact (initial_survives host.downward rank (fun T sub=>Bulk.Partite.downward legal sub)).mp live
  · intro g
    obtain ⟨rank,legal⟩ := host.legal S g
    exact ⟨rank,legal,(initial_survives host.downward rank (fun T sub=>Bulk.Partite.downward legal sub)).mpr g⟩

theorem initial_lowerHost (host : Robust.Instance (partite q n) (Robust.partClasses q n) q (h+1) lam n ζ G m Z)
    (budget : ζ≤δ) : LowerHost q (h+1) n δ (terminalGood (h+1) (initialHoles (partite q n) G (h+1))) := by
  rw [initial_good host]
  exact ⟨host.empty_good,host.downward,fun S hs=>(host.legal S hs).2,fun S hs rank i _ =>
    (host.extensions S hs rank _ (part_member i)).trans (mul_le_mul_of_nonneg_right budget (Nat.cast_nonneg n))⟩

theorem closed_lowerHost (closed : (D.rule T overloaded κ χ η).closed R) (empty : ∅∉R) (kn : 0≤κ)
    (room : (2:ℝ)^h*κ≤δ) : LowerHost q (h+1) n δ (terminalGood (h+1) R) := by
  refine ⟨⟨Nat.succ_pos _,by simp [mem_partite],fun f hf sub=>empty (Subset.antisymm sub (empty_subset _) ▸ hf)⟩,?_,
    fun _ live=>live.2.1,?_⟩
  · intro S live b sub
    exact ⟨(card_le_card sub).trans_lt live.1,Bulk.Partite.downward live.2.1 sub,fun f hf inc=>live.2.2 f hf (inc.trans sub)⟩
  · intro S live low i _
    let L := part n i
    have inc : Robust.missing (terminalGood (h+1) R) (partite q n) S L ⊆
        (L \ S).filter (fun v=>∃ f∈R,f⊆insert v S) := by
      intro v hv
      obtain ⟨part,free,legal,no⟩ := mem_filter.mp hv
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨part,free⟩,?_⟩
      by_contra! none
      exact no ⟨by rwa [card_insert_of_notMem free],by rwa [card_insert_of_notMem free],none⟩
    have cap (b : Physical q n) (sub : b⊆S) : extensionLoad R b≤κ*n := by
      have rk := card_le_card sub
      have sur : Survives R b := fun f hf inc=>live.2.2 f hf (inc.trans sub)
      exact ((Closing.after_closure _ closed b (by omega) sur).1 (by omega)).le
    have bound := (Nat.cast_le (α:=ℝ).mpr (card_le_card inc)).trans (deleted_extension_bound R S L live.2.2 cap)
    have pow := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by omega : S.card≤h)
    exact bound.trans (by linarith only [mul_le_mul_of_nonneg_right pow (mul_nonneg kn (Nat.cast_nonneg n)),
      mul_le_mul_of_nonneg_right room (Nat.cast_nonneg n)])

theorem closed_bans (closed : (D.rule T overloaded κ χ η).closed R) (F : Finset (Physical q n)) {base : ℝ}
    (fee : ∀C∈partite q n h,(degree F C:ℝ)≤base*n) (room : base+χ≤δ) :
    ∀C∈terminalGood (h+1) R,C.card=h → (degree (F∪T) C:ℝ)≤δ*n := by
  intro C live rank
  have baseCap := fee C (rank ▸ live.2.1)
  have retired : (degree T C:ℝ)≤χ*n := ((Closing.after_closure _ closed C rank.le live.2.2).2.2 rank).1
  have add : (degree (F∪T) C:ℝ)≤degree F C+degree T C := by
    unfold degree;rw [filter_union];exact_mod_cast card_union_le ..
  linarith only [baseCap,retired,add,mul_le_mul_of_nonneg_right room (Nat.cast_nonneg n)]

theorem initial_remaining (host : Robust.Instance (partite q n) (Robust.partClasses q n) q (h+1) lam n ζ G m Z)
    (rank : D.H⊆partite q n (h+1)) (defects : D.defects=Robust.defects G (partite q n (h+1)) m lam) :
    D.remaining (initialHoles (partite q n) G (h+1)) ∅=D.H∩full (h+1) G m lam := by
  simpa [Survives] using D.remaining_eq host rank defects ∅ ∅

theorem remaining_union (drops retired : Finset (Physical q n)) :
    (D.remaining R T).filter (fun f=>Survives drops f ∧ f∉retired)=D.remaining (R∪drops) (T∪retired) := by
  ext f
  rw [mem_filter]
  simp only [remaining,Damage.survivingReserve,mem_filter]
  simp only [Survives,forall_mem_union]
  simp only [mem_union,not_or]
  tauto

theorem good_union (drops : Finset (Physical q n)) :
    terminalGood (h+1) (R∪drops)={f∈terminalGood (h+1) R | Survives drops f} := by
  ext f
  change (f.card<h+1 ∧ f∈partite q n f.card ∧ Survives (R∪drops) f) ↔ (f.card<h+1 ∧ f∈partite q n f.card ∧ Survives R f) ∧ Survives drops f
  simp only [Survives,forall_mem_union]
  tauto

/-- The returned edits, living complex, survivors and forbidden budget all
come from the same execution of the priority rule. -/
theorem closed_repair {initial : Finset (Physical q n)} (a : Archive D κ χ η initial R T overloaded)
    (ret F : Finset (Physical q n)) (rank : ∀f∈ret,f.card=h+1) (overloaded' : Physical q n→Prop)
    (mono : ∀f,overloaded f → overloaded' f) {base : ℝ} (kn : 0≤κ) (low : (2:ℝ)^h*κ≤δ) (top : base+χ≤δ)
    (cap : ∀S∈partite q n h,(degree F S:ℝ)≤base*n) :
    ∃ log : List (ℕ×Physical q n),∃ Z,
      (D.rule (T∪ret) overloaded' κ χ η).Run R log Z ∧ (D.rule (T∪ret) overloaded' κ χ η).closed Z ∧
      Nonempty (Archive D κ χ η initial Z (T∪ret) overloaded') ∧
      let drops := (log.map Prod.snd).toFinset
      Z=R∪drops ∧ (D.remaining R T).filter (fun f=>Survives drops f ∧ f∉ret)=D.remaining Z (T∪ret) ∧
      terminalGood (h+1) Z={f∈terminalGood (h+1) R | Survives drops f} ∧
      (∅∈Z ∨ LowerHost q (h+1) n δ (terminalGood (h+1) Z) ∧ (∀S∈drops,0<S.card ∧ S.card≤h) ∧
        ∀S∈terminalGood (h+1) Z,S.card=h → (degree (F∪(T∪ret)) S:ℝ)≤δ*n) := by
  let rule := D.rule (T∪ret) overloaded' κ χ η
  obtain ⟨log,Z,run,done⟩ := rule.close R
  obtain ⟨archive⟩ := (a.next ret rank overloaded' mono).batch run
  have eq := run.records rule
  refine ⟨log,Z,run,done,⟨archive⟩,eq,by rw [eq,remaining_union],by rw [eq,good_union],?_⟩
  by_cases empty : ∅∈Z
  · exact Or.inl empty
  refine Or.inr ⟨closed_lowerHost done empty kn low,?_,closed_bans done F cap top⟩
  intro S hs
  refine ⟨card_pos.mpr (nonempty_iff_ne_empty.mpr (fun nil=>empty ?_)),run.ranks rule S (List.mem_toFinset.mp hs)⟩
  exact eq ▸ mem_union_right _ (nil ▸ hs)

end DesignThresholds.ReservePattern.PartiteDamage
