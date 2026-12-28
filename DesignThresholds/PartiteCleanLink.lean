module

public import DesignThresholds.PartitePivotSample
public import DesignThresholds.PivotClean

@[expose] public section

/-! Link instances for transversal pivots. A missing link face is charged to
a single lost physical extension or to a defect of the surviving demand. -/
noncomputable section
open scoped Classical
namespace DesignThresholds.Precover.Partite
open Finset Cascade
variable {q n j r lam : ℕ}
abbrev Point (q n : ℕ) := Fin q × Fin n
abbrev Row (q n : ℕ) := Finset (Point q n)

def liveDefects (r lam : ℕ) (records : Finset (Row q n)) (m : Row q n→ℕ) :=
  (partite q n r).filter (fun f => Survives records f ∧ m f≠lam)

namespace Pivot
variable (S : Pivot q n j)

def linkGood (r : ℕ) (records : Finset (Row q n)) : Set (Row (q-j) n) :=
  {I | I.card < r-j ∧ I∈partite (q-j) n I.card ∧ Survives records (S.lift I)}

theorem lift_insert (I : Row (q-j) n) (v : Point (q-j) n) : S.lift (insert v I)=insert (S.vertex v) (S.lift I) := by
  ext x; simp [lift,or_left_comm]

theorem lift_new {I : Row (q-j) n} {v} (out : v∉I) : S.vertex v∉S.lift I := by
  intro h
  exact out ((mem_map' _).mp ((mem_union.mp h).resolve_left (S.vertex_off v)))

theorem link_instance (jr : j<r) (records : Finset (Row q n)) (live : Survives records S.base)
    (m : Row q n→ℕ) (cap : ∀e,m e≤lam)
    (support : ∀ E,S.base⊆E → m E≠0 → E∈partite q n r ∧ Survives records E)
    {b d ζ : ℝ} (bn : 0≤b) (dn : 0≤d) (load : ∀ T,extensionLoad records T≤b)
    (defects : ∀ R∈partite q n (r-1),Survives records R → (degree (liveDefects r lam records m) R:ℝ)≤d)
    (tolerance : 2^r*b+d≤ζ*n)
    (Z : Finset (Row (q-j) n)) (forbidden : Z⊆partite (q-j) n (q-j))
    (forbDegree : ∀e∈partite (q-j) n (r-j),(degree Z e:ℝ)≤ζ*(n:ℝ)^(q-j-(r-j))) :
    Robust.Instance (partite (q-j) n) (Robust.partClasses (q-j) n) (q-j) (r-j) lam n ζ
      (S.linkGood r records) (fun e=>m (S.lift e)) Z := by
  let lost (R : Row q n) := (univ \ R).filter (fun v=>∃T∈records,T⊆insert v R)
  have cost (R : Row q n) (size : R.card≤r) (ok : Survives records R) : ((lost R).card:ℝ)≤2^r*b :=
    (deleted_extension_bound records R univ ok (fun T _ => load T)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) size) bn)
  have keep {E F : Row q n} (alive : Survives records E) (sub : F⊆E) : Survives records F :=
    fun H hH part => alive H hH (part.trans sub)
  refine ⟨⟨by simpa using Nat.sub_pos_of_lt jr,by simp [mem_partite],by simpa [lift] using live⟩,
    fun I ok => ⟨ok.1,ok.2.1⟩,
    fun I ok T inc => ⟨(card_le_card inc).trans_lt ok.1,Bulk.Partite.downward ok.2.1 inc,
      keep ok.2.2 (S.lift_subset.mpr inc)⟩,?_,fun _ => cap _,?_,?_,forbidden,forbDegree⟩
  · intro I ok low L _
    have size : (S.lift I).card≤r := by rw [lift_card]; have := ok.1; omega
    apply le_trans _ ((cost _ size ok.2.2).trans ((le_add_of_nonneg_right dn).trans tolerance))
    apply Nat.cast_le.mpr (card_le_card_of_injOn S.vertex ?_ S.vertex.injective.injOn)
    intro v hv
    obtain ⟨_,new,legal,no⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,S.lift_new new⟩,?_⟩
    by_contra! yes
    exact no ⟨(card_insert_of_notMem new).trans_lt low,(card_insert_of_notMem new).symm ▸ legal,
      S.lift_insert I v ▸ yes⟩
  · intro I nz
    obtain ⟨rank,ok⟩ := support _ subset_union_left nz
    rw [← Nat.add_sub_of_le jr.le] at rank
    have legal := S.lift_transversal.mp rank
    refine ⟨legal,fun T part => ⟨(card_lt_card part).trans_eq (mem_partite.mp legal).1,
      Bulk.Partite.downward legal part.subset,keep ok (S.lift_subset.mpr part.subset)⟩⟩
  · intro I legal
    let R := S.lift I
    let rows := (Robust.defects (S.linkGood r records) (partite (q-j) n (r-j)) (fun E => m (S.lift E)) lam).filter (I⊆·)
    change (rows.card:ℝ)≤_
    have li := (mem_partite.mp legal).1
    have size : R.card+1=r := by dsimp only [R];rw [lift_card,li];omega
    by_cases nz : rows.Nonempty
    · have spec (e) (h : e∈rows) : e∈partite (q-j) n (r-j) ∧ I⊂e ∧
          Robust.GoodFace (S.linkGood r records) e ∧ m (S.lift e)≠lam := by
        obtain ⟨defect,inc⟩ := mem_filter.mp h
        obtain ⟨rank,good,wrong⟩ := mem_filter.mp defect
        have er := (mem_partite.mp rank).1
        exact ⟨rank,Finset.ssubset_iff_subset_ne.mpr ⟨inc,fun eq =>by rw [eq] at li;omega⟩,good,wrong⟩
      obtain ⟨e,he⟩ := nz
      obtain ⟨_,inc,g,_⟩ := spec e he
      have alive : Survives records R := (g I inc).2.2
      have rk : R∈partite q n (r-1) := by
        have h := S.lift_transversal.mpr legal
        rwa [show j+(r-j-1)=r-1 by omega] at h
      let B := (liveDefects r lam records m).filter (R⊆·)
      have charge : rows.map S.embedding⊆(lost R).image (fun v => insert v R) ∪ B := by
        intro E hE
        obtain ⟨f,hf,rfl⟩ := mem_map.mp hE
        obtain ⟨fr,inc,_,wrong⟩ := spec f hf
        have top : S.lift f∈partite q n r := by simpa only [Nat.add_sub_of_le jr.le] using S.lift_transversal.mpr fr
        have sub : R⊆S.lift f := S.lift_subset.mpr inc.subset
        by_cases clean : Survives records (S.lift f)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨top,clean,wrong⟩,sub⟩)
        · have one : ((S.lift f)\R).card=1 := by rw [card_sdiff_of_subset sub,(mem_partite.mp top).1];omega
          obtain ⟨v,eq⟩ := card_eq_one.mp one
          have vn := (mem_sdiff.mp (eq ▸ mem_singleton_self v : v∈S.lift f\R)).2
          have ext : insert v R=S.lift f := by rw [←singleton_union,←eq,sdiff_union_of_subset sub]
          have failure : ∃t∈records,t⊆insert v R := by simpa [ext,Survives] using clean
          exact mem_union_left _ (mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,vn⟩,failure⟩,ext⟩)
      have count := (card_le_card charge).trans (card_union_le ..)
      rw [card_map] at count
      apply (Nat.cast_le (α:=ℝ).mpr count).trans
      rw [Nat.cast_add]
      apply le_trans _ tolerance
      exact add_le_add ((Nat.cast_le.mpr card_image_le).trans (cost R (by omega) alive)) (defects R rk alive)
    · have nn : 0≤ζ*n := le_trans (by positivity) tolerance
      simpa [not_nonempty_iff_eq_empty.mp nz] using nn

end Pivot
end DesignThresholds.Precover.Partite
