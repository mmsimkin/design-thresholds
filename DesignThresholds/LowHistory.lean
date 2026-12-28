module

public import DesignThresholds.LowFibre
public import DesignThresholds.RepairBands

@[expose] public section

/-! Deterministic tests on the disclosed coordinates of a successful
history. No mark outside a low star is consulted in these tests. -/
noncomputable section
namespace DesignThresholds.Process.Arrival
open Finset Bulk Bulk.Product
open scoped Classical
variable {V : Type} [DecidableEq V] {Q F L : Finset (Finset V)} {r n lam t : ℕ}

def coreMarks : Finset Mark := univ.filter (fun z=>z.1=true)
def lateMarks : Finset Mark := univ.filter (fun z=>z.2.2≠.later)
def visibleLate (Q L : Finset (Finset V)) (y : Q→Mark) :=
  (observed Q (L.biUnion (star Q))).filter (fun i=> (y i).2.2≠.later)

structure GoodHistory (Q F L : Finset (Finset V)) (r n lam t : ℕ) (y : Q→Mark) : Prop where
  low : L⊆F
  small : (L.card:ℝ)≤(n:ℝ)^(1/4:ℝ)
  seen : ∀e∈L,degree (flags (L.biUnion (star Q)) y Prod.fst) e<t
  noPath : ¬LowPath (blockFaces Q r) F (visibleLate Q L y) (·∈L)
  noOverlap : ¬LowOverlap (blockFaces Q r) F (visibleLate Q L y) (·∈L)
  enoughLate : ∀e∈L,lam≤(visibleLate Q L y∩Product.star (blockFaces Q r) e).card
  earlyCore : ∀i : Q,i.val∈L.biUnion (star Q) → (y i).1=true → (y i).2.2=.early

theorem core_physical (x : Q→Mark) :
    (sampled (fun _=>coreMarks) x).map (Function.Embedding.subtype _) = flags Q x Prod.fst := by
  simp [flags,observed,sampled,coreMarks]

theorem lowSet_sampled (shape : ∀e∈F,e.card=r) (t : ℕ) (x : Q→Mark) :
    lowSet Q F t x=F.filter (lowFace r (sampled (fun _=>coreMarks) x) t) := by
  unfold lowSet
  apply filter_congr;intro e he
  rw [←core_physical,LowRepair.projected_degree _ (shape e he),inter_comm]
  rfl

theorem low_star_scope {e} (he : e∈L) {i : Q} (side : i∈Product.star (blockFaces Q r) e) :
    i.val∈L.biUnion (star Q) :=
  mem_biUnion.mpr ⟨e,he,mem_filter.mpr ⟨i.property,(mem_powersetCard.mp (mem_filter.mp side).2).1⟩⟩

theorem visible_pinned {x y : Q→Mark} (fixed : pinned (L.biUnion (star Q)) y x) :
    visibleLate Q L y=sampled (fun _=>lateMarks) x∩observed Q (L.biUnion (star Q)) := by
  ext i
  simp only [visibleLate,observed,sampled,lateMarks,mem_filter,mem_inter,mem_univ,true_and]
  constructor
  · rintro ⟨seen,late⟩;exact ⟨fixed i seen ▸ late,seen⟩
  · rintro ⟨late,seen⟩;exact ⟨seen,fixed i seen ▸ late⟩

theorem goodHistory_of_sample {b : ℝ} (shape : ∀e∈F,e.card=r) (x y : Q→Mark)
    (fixed : pinned (L.biUnion (star Q)) y x) (low : lowSet Q F ⌈b*Real.log n⌉₊ x=L)
    (legal : ∀i : Q, (x i).1=true → (x i).2.2=.early)
    (success : ¬arrivalFailure F r n lam b (sampled (fun _=>coreMarks) x) (sampled (fun _=>lateMarks) x)) :
    GoodHistory Q F L r n lam ⌈b*Real.log n⌉₊ y := by
  let C := sampled (fun _ : Q=>coreMarks) x
  let S := sampled (fun _ : Q=>lateMarks) x
  let t := ⌈b*Real.log n⌉₊
  have filt : F.filter (lowFace r C t)=L := (lowSet_sampled shape t x).symm.trans low
  have inside (e) (he : e∈L) := (mem_filter.mp (filt ▸ he : e∈F.filter (lowFace r C t)))
  have sub : visibleLate Q L y⊆S := (visible_pinned fixed).le.trans inter_subset_left
  have transfer {e f} (close : Near (blockFaces Q r) (visibleLate Q L y) e f) : Near (blockFaces Q r) S e f :=
    close.elim Or.inl (fun ⟨i,hi,ei,fi⟩=>Or.inr ⟨i,sub hi,ei,fi⟩)
  refine ⟨fun e he=>(inside e he).1,?_,?_,?_,?_,?_,?_⟩
  · rw [←filt];exact (lt_of_not_ge (fun bad=>success (Or.inl bad))).le
  · intro e he
    rw [←fixed_low_degree fixed e he]
    exact (mem_filter.mp (low ▸ he : e∈lowSet Q F t x)).2
  · rintro ⟨e,he,f,hf,ne,el,fl,g,eg,gf⟩
    exact success (Or.inr (Or.inl ⟨e,he,f,hf,ne,(inside e el).2,(inside f fl).2,g,transfer eg,transfer gf⟩))
  · rintro ⟨f,hf,fl,i,hi,fi,j,hj,ji,fj,g,gi,gf,gj⟩
    exact success (Or.inr (Or.inr (Or.inl ⟨f,hf,(inside f fl).2,i,sub hi,fi,j,sub hj,ji,fj,g,gi,gf,gj⟩)))
  · intro e he
    have card : lam≤(Product.star (blockFaces Q r) e∩S).card := le_of_not_gt fun bad=>
      success (Or.inr (Or.inr (Or.inr ⟨e,(inside e he).1,bad⟩)))
    have stars : Product.star (blockFaces Q r) e⊆observed Q (L.biUnion (star Q)) :=
      fun i h=>mem_filter.mpr ⟨mem_univ _,low_star_scope he h⟩
    rw [visible_pinned fixed,inter_assoc,inter_eq_right.mpr stars,inter_comm];exact card
  · intro i seen bit;rw [←fixed i seen] at bit ⊢;exact legal i bit

end DesignThresholds.Process.Arrival
