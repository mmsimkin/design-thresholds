module

public import DesignThresholds.ClosingArchive
public import DesignThresholds.DynamicHistory

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! The actual post-attempt closure and the repair batch it supplies to
the physical template. The empty-set obstruction retains its cascade history. -/
noncomputable section
namespace DesignThresholds.ReservePattern.OrdinaryDamage
open Finset Cascade Template.TopPlacement Template.Signed
open scoped Classical

def liveComplex {n : ℕ} (h : ℕ) (R : Finset (LowerSet n)) (S : LowerSet n) := S.card≤h ∧ Survives R S

theorem live_initial {n q h lam : ℕ} {O : Set (LowerSet n)} {m : LowerSet n→ℕ}
    {Z : Finset (LowerSet n)} {ζ : ℝ} (data : Robust.Instance (ordinary n) {univ} q (h+1) lam n ζ O m Z)
    (S : LowerSet n) : liveComplex h (initialHoles (ordinary n) O (h+1)) S ↔ S∈O := by
  constructor
  · rintro ⟨rank,live⟩
    exact (initial_survives data.downward (by omega : S.card<h+1) (fun _ _ => mem_ordinary.mpr rfl)).mp live
  · intro good
    have size := (data.legal S good).1
    exact ⟨by omega,(initial_survives data.downward size (fun _ _ => mem_ordinary.mpr rfl)).mpr good⟩

theorem live_union {n : ℕ} (h : ℕ) (R drops : Finset (LowerSet n)) :
    goodAfter (liveComplex h R) drops=liveComplex h (R∪drops) := by
  funext S
  apply propext
  simp only [goodAfter,liveComplex,Survives,forall_mem_union]
  tauto

theorem missing_live {n h : ℕ} (R : Finset (LowerSet n)) (I : LowerSet n) (rank : I.card<h)
    (live : liveComplex h R I) {κ : ℝ} (kn : 0≤κ) (cap : ∀ C : LowerSet n, extensionLoad R C≤2*κ*n) :
    ((univ.filter (fun v => v∉I ∧ ¬liveComplex h R (insert v I))).card:ℝ)≤(2:ℝ)^(h+1)*κ*n := by
  let lost := (univ\I).filter (fun v => ∃ T∈R,T⊆insert v I)
  have sub : univ.filter (fun v => v∉I ∧ ¬liveComplex h R (insert v I)) ⊆ lost := by
    intro v hv
    obtain ⟨_,free,no⟩ := mem_filter.mp hv
    have size : (insert v I).card≤h := by rw [card_insert_of_notMem free]; omega
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,free⟩,?_⟩
    by_contra! miss
    exact no ⟨size,miss⟩
  have h := deleted_extension_bound R I univ live.2 (fun T _ => cap T)
  apply (Nat.cast_le.mpr (card_le_card sub)).trans (h.trans _)
  rw [pow_succ]
  have le := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) rank.le
  nlinarith only [mul_le_mul_of_nonneg_right le (show 0≤2*κ*n by positivity)]

variable {q h n b : ℕ} {D : OrdinaryDamage q h n} {κ χ η : ℝ} {init R T : Finset (LowerSet n)}
variable {oldOver : LowerSet n→Prop} {p : DynamicPlan q h b} {original Y blocks : Finset (LowerSet n)} {ε : ℝ}

theorem archive_fresh {G : Closing n h} {log Z} (run : G.Run R log Z) :
    Disjoint R (log.map Prod.snd).toFinset := by
  induction run with
  | nil => simp
  | @cons R j S log Z pick tail ih =>
    apply disjoint_left.mpr
    intro f hf hit
    rw [List.map_cons,List.toFinset_cons] at hit
    rcases mem_insert.mp hit with eq|mem
    · exact pick.new G (by simpa only [eq] using hf)
    · exact disjoint_left.mp ih (mem_insert_of_mem hf) mem

theorem remaining_union (newT drops : Finset (LowerSet n)) :
    survivedX (D.remaining R T) drops newT=D.remaining (R∪drops) (T∪newT) := by
  ext f
  simp only [survivedX,remaining,Damage.survivingReserve,mem_filter,Survives,forall_mem_union]
  simp only [mem_union,not_or]
  tauto

/-- Old lower and retired lists are retained. On success the batch has the
literal new lower and upper edits, and its repaired host has the exact
post-closure reserve, forbidden family, and good complex. -/
theorem closed_batch_run (a : Archive D κ χ η init R T oldOver) (s : Snapshot p original Y blocks ε)
    (F newT prior : Finset (LowerSet n)) (newOver : LowerSet n→Prop) (mono : ∀ S,oldOver S → newOver S)
    (retRank : ∀ f∈newT,f.card=h+1) (paid : prior⊆R)
    (good : s.good=liveComplex h R) (reserve : s.X=D.remaining R T)
    (ban : s.forbidden=F∪T) {base : ℝ}
    (fixedCap : ∀ C : LowerSet n,C.card=h → (degree F C:ℝ)≤base*n)
    (kn : 0≤κ) (scale : 1≤κ*n) (lower : ∀ C : LowerSet n,extensionLoad init C≤κ*n+1)
    (lowRoom : (2:ℝ)^(h+1)*κ≤p.tolerance) (topRoom : base+χ≤p.tolerance) :
    ∃ Z : Finset (LowerSet n), (∃ log, (D.rule (T∪newT) newOver κ χ η).Run R log Z) ∧
      Nonempty (Archive D κ χ η init Z (T∪newT) newOver) ∧
      (D.rule (T∪newT) newOver κ χ η).closed Z ∧
      (∅∈Z ∨ ∃ d : s.Batch, Disjoint prior d.drops ∧ d.retired=newT ∧ Z=R∪d.drops ∧
        goodAfter s.good d.drops=liveComplex h Z ∧
        survivedX s.X d.drops d.retired=D.remaining Z (T∪newT) ∧ s.forbidden∪d.retired=F∪(T∪newT)) := by
  let rule := D.rule (T∪newT) newOver κ χ η
  obtain ⟨log,Z,run,closed⟩ := rule.close R
  obtain ⟨archive⟩ := (a.next newT retRank newOver mono).batch run
  refine ⟨Z,⟨log,run⟩,⟨archive⟩,closed,?_⟩
  by_cases empty : ∅∈Z
  · exact Or.inl empty
  right
  let edits := (log.map Prod.snd).toFinset
  have eq : Z=R∪edits := run.records rule
  have fresh : Disjoint prior edits := (archive_fresh run).mono_left paid
  have same : goodAfter s.good edits=liveComplex h Z := by rw [good,eq,live_union]
  have fixed : s.forbidden∪newT=F∪(T∪newT) := by rw [ban,union_assoc]
  let batch : s.Batch := {
    drops := edits
    retired := newT
    ranks := by
      intro C hc
      refine ⟨card_pos.mpr (nonempty_iff_ne_empty.mpr (fun nil => empty ?_)),run.ranks rule C (List.mem_toFinset.mp hc)⟩
      rw [eq]; exact mem_union_right _ (nil ▸ hc)
    faces := retRank
    missing := by
      rw [same]
      intro C rank live
      apply (missing_live Z C rank live kn (fun T => (archive.lower.load_bound lower T).trans (by linarith only [scale]))).trans
      exact mul_le_mul_of_nonneg_right lowRoom (Nat.cast_nonneg _)
    avoid := by
      rw [same,fixed]
      intro C size live
      have noRet := ((rule.after_closure closed C size.le live.2).2.2 size).1
      have cost : (degree (F∪(T∪newT)) C:ℝ)≤degree F C+degree (T∪newT) C := by
        unfold degree
        rw [filter_union]; exact_mod_cast card_union_le ..
      have rc : (degree (T∪newT) C:ℝ)≤χ*n := noRet
      linarith only [cost,fixedCap C size,rc,mul_le_mul_of_nonneg_right topRoom (Nat.cast_nonneg n)] }
  exact ⟨batch,fresh,rfl,eq,same,by change survivedX s.X edits newT= _; rw [eq,reserve,remaining_union],fixed⟩

theorem closed_batch (a : Archive D κ χ η init R T oldOver) (s : Snapshot p original Y blocks ε)
    (F newT prior : Finset (LowerSet n)) (newOver : LowerSet n→Prop) (mono : ∀ S,oldOver S → newOver S)
    (retRank : ∀ f∈newT,f.card=h+1) (paid : prior⊆R)
    (good : s.good=liveComplex h R) (reserve : s.X=D.remaining R T)
    (ban : s.forbidden=F∪T) {base : ℝ}
    (fixedCap : ∀ C : LowerSet n,C.card=h → (degree F C:ℝ)≤base*n)
    (kn : 0≤κ) (scale : 1≤κ*n) (lower : ∀ C : LowerSet n,extensionLoad init C≤κ*n+1)
    (lowRoom : (2:ℝ)^(h+1)*κ≤p.tolerance) (topRoom : base+χ≤p.tolerance) :
    ∃ Z : Finset (LowerSet n), Nonempty (Archive D κ χ η init Z (T∪newT) newOver) ∧
      (D.rule (T∪newT) newOver κ χ η).closed Z ∧
      (∅∈Z ∨ ∃ d : s.Batch, Disjoint prior d.drops ∧ d.retired=newT ∧ Z=R∪d.drops ∧
        goodAfter s.good d.drops=liveComplex h Z ∧
        survivedX s.X d.drops d.retired=D.remaining Z (T∪newT) ∧ s.forbidden∪d.retired=F∪(T∪newT)) := by
  obtain ⟨Z,_,archive,closed,result⟩ := closed_batch_run a s F newT prior newOver mono retRank paid
    good reserve ban fixedCap kn scale lower lowRoom topRoom
  exact ⟨Z,archive,closed,result⟩

end DesignThresholds.ReservePattern.OrdinaryDamage
