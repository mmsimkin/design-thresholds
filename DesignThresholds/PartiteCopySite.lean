module

public import DesignThresholds.PartitePhysicalCopies

@[expose] public section

/-! A whole top-rank site, including its signed projection witness and the
persistent old-parent charge of every face of its physical simple copy. -/
noncomputable section
namespace DesignThresholds.PartiteLift
open Finset Replacement Template.Copies
open scoped Classical
variable {q n h : ℕ}
abbrev CopiesMap (q n : ℕ) := Physical q n → Finset (Physical q n)

structure CopyRecord (P : RecordMap q n) (S : Physical q n) (G : Set (Physical q n))
    (ban : Finset (Physical q n)) (h w : ℕ) (z : SignedRows (Fin q) (Fin n)) (J : Finset (Physical q n))
    (fresh : Physical q n) : Prop where
  typed : ∀b∈z.support,Typed (S.image Prod.fst) b
  marginal_eq : ∀I⊆S.image Prod.fst,I≠S.image Prod.fst → marginal I z=inputs P S I
  balance : (fun e=>indicator J e-z e)∈balancedGroup q (h+1) n
  rank : J⊆partite q n (h+1)
  short : J.card≤w
  safe : ∀e∈J,Robust.GoodFace G e ∧ e∉ban
  parent : ∀e∈J,∃T∈partite q n h,T⊆S ∧ ∃b∈(P T).support,b.card=h ∧ e\fresh⊆b

def topWidth (q h M : ℕ) := (2^(h+1)*M)*(q.choose (h+1))^2
def topLabels (q h M : ℕ) := 2*((2^(h+1)*M)*(h+1))+q+(2^(h+1)*M)*(q*(2^q+1))
def topTests (q h M : ℕ) := max ((2^(h+1)*M)*2^(h+1)) (topWidth q h M*2^(h+1))

theorem make_copy {E : Type*} [DecidableEq E] {M : ℕ} (P : RecordMap q n) (G : Set (Physical q n))
    (low : Prior h M P G) (S : Physical q n) (sz : S∈partite q n (h+1))
    (face : E→Physical q n) (W : Finset E) (forbidden : Finset (Physical q n))
    {n₀ : ℕ} {L : ℕ→ℝ} {C a ε δ δ₀ ε₀ : ℝ}
    (cal : PlacementCalibration (h+1) (topTests q h M) (topLabels q h M) (topWidth q h M) C a L δ₀ ε₀ n₀)
    (rq : h+1<q) (hn : n₀≤n) (ep : 0<ε) (small : ε≤ε₀) (dp : δ≤δ₀) (ap : 0≤a)
    (host : LowerHost q (h+1) n δ G) (ban : ∀T∈G,T.card=h → (degree forbidden T:ℝ)≤(δ+a*ε)*n)
    (sizes : ∀e∈W,(face e).card=h+1) (load : ∀T : Physical q n,T.card≤h →
      ((through face W T).card:ℝ)≤L T.card*ε*(n:ℝ)^(h+1-T.card)) :
    let O := previousLabels (S.image Prod.fst) (inputs P S)
    ∃z J fresh,CopyRecord P S G forbidden h (topWidth q h M) z J fresh ∧ Disjoint O fresh ∧
      (∀e∈J,e∉W.image face) ∧ ∀e∈J,∀T⊆e,T.card≤h → ¬T⊆O →
        ((through face W T).card:ℝ)<L T.card*ε*(n:ℝ)^(h+1-T.card)/2 := by
  intro O
  let A := S.image Prod.fst
  let B := inputs P S
  let w := 2^(h+1)*M
  have kA : A.card=h+1 := (mem_partite.mp sz).2
  obtain ⟨ok,tp,oldCap,_⟩ := low.at_site S sz
  have oSize : O.card≤w*(h+1) := by simpa only [kA] using previousLabels_bound A B M ok tp oldCap
  obtain ⟨f,_,margin,signed,safe⟩ := top_terms P G low S sz face W forbidden cal rq hn ep small dp ap
    (by unfold topLabels;omega) (le_max_left ..) host ban sizes load
  let z := lift A f B
  obtain ⟨J,rank,short,balance,chosen⟩ := physical_copies A kA z O G face W forbidden cal rq hn ep small dp ap
    (w:=w) (by unfold topLabels;change _≤2*(w*(h+1))+q+w*(q*(2^q+1));omega) (le_max_right ..)
    host ban sizes load signed (fun b ht=>(safe b ht).1) (fun b ht=>(safe b ht).2.1) (fun b ht=>(safe b ht).2.2.2)
  let fresh := (J.biUnion id)\O
  refine ⟨z,J,fresh,⟨(fun b hb=>(safe b hb).1),margin,balance,rank,short,(fun e he=>⟨(chosen e he).1,(chosen e he).2.1⟩),?_⟩,
    disjoint_sdiff_self_right,fun e he=>(chosen e he).2.2.1,fun e he=>(chosen e he).2.2.2.2⟩
  intro e he
  obtain ⟨b,hb,inside⟩ := (chosen e he).2.2.2.1
  obtain ⟨i,hi,_,t,ht,owner⟩ := (safe b hb).2.2.1
  let K := A.erase i
  have small : K.card=h := by change (A.erase i).card=h;exact Nat.succ.inj ((card_erase_add_one (show i∈A from hi)).trans kA)
  have sub : K⊆A := erase_subset ..
  have ne : K≠A := fun eq=>notMem_erase i A (show i∈K by rw [eq];exact hi)
  refine ⟨restrict K S,small ▸ restrict_rank sz sub,filter_subset ..,t,ht,(typed_card (tp K sub ne t ht)).trans small,?_⟩
  intro x hx
  obtain ⟨inE,notFresh⟩ := mem_sdiff.mp hx
  have fixed : x∈O := by by_contra no;exact notFresh (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨e,he,inE⟩,no⟩)
  exact owner (mem_inter.mpr ⟨inside (mem_inter.mpr ⟨inE,fixed⟩),fixed⟩)

theorem CopyRecord.rebase {P P' : RecordMap q n} {S : Physical q n} {G H : Set (Physical q n)}
    {ban ban' J : Finset (Physical q n)} {w} {z : SignedRows (Fin q) (Fin n)} {f : Physical q n}
    (sz : S∈partite q n (h+1)) (was : CopyRecord P S G ban h w z J f)
    (same : ∀T⊆S,T.card≤h → P' T=P T) (clean : ∀e∈J,Robust.GoodFace H e ∧ e∉ban') :
    CopyRecord P' S H ban' h w z J f := by
  refine ⟨was.typed,?_,was.balance,was.rank,was.short,clean,?_⟩
  · intro I sub ne
    have small := (card_lt_card (ssubset_of_subset_of_ne sub ne)).trans_eq (mem_partite.mp sz).2
    exact (was.marginal_eq I sub ne).trans (same (restrict I S) (filter_subset ..) ((mem_partite.mp (restrict_rank sz sub)).1.le.trans (Nat.le_of_lt_succ small))).symm
  · intro e he
    obtain ⟨T,ht,sub,u,hu,size,inc⟩ := was.parent e he
    exact ⟨T,ht,sub,u,(same T sub (mem_partite.mp ht).1.le).symm ▸ hu,size,inc⟩

end DesignThresholds.PartiteLift
