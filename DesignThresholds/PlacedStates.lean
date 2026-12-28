module

public import DesignThresholds.PhysicalCopyStage
public import DesignThresholds.OrdinaryRooted

@[expose] public section

/-! Use the two placed states of an ordinary rooted piece on the actual
abstract candidate list. Physical blocks and issued occurrences are distinct. -/
namespace DesignThresholds.Template
open RefinedAbsorption Shared Finset
variable {V E T : Type*} [DecidableEq V] [DecidableEq E] [DecidableEq T]

theorem decomp_matching {q r : ℕ} {X Q : Finset (Finset V)} (h : IsDecomposition q r X Q) :
    Matching (powersetCard r) Q ∧ covered (powersetCard r) Q = X := by
  constructor
  · intro b hb b' hb' f hf hf'
    exact Classical.byContradiction fun ne =>
      disjoint_left.mp (h.disjoint_cliqueEdges hb hb' ne) hf hf'
  · ext f
    rw [mem_covered]
    constructor
    · rintro ⟨b,hb,fb⟩
      exact h.cliqueEdges_subset hb fb
    · intro hf
      have eq := h.mult_eq f (h.rgraph f hf)
      rw [ite_eq_left hf] at eq
      have pos : 0<(Q.filter (f⊆·)).card := by change 0<cliqueMult Q f; omega
      obtain ⟨b,hb⟩ := card_pos.mp pos
      exact ⟨b,(mem_filter.mp hb).1,mem_powersetCard.mpr ⟨(mem_filter.mp hb).2,h.rgraph f hf⟩⟩

/-- Choose one issued occurrence for each block of a physical matching. -/
theorem lift_block_matching (tickets : Finset T) (block : T→E) (bd : E→Finset V)
    (M : Finset E) (sub : M⊆tickets.image block) (matched : Matching bd M) :
    ∃ selected ⊆ tickets, Matching (fun i => bd (block i)) selected ∧
      covered (fun i => bd (block i)) selected = covered bd M := by
  classical
  have has (b : M) : ∃ t∈tickets, block t=b.val := mem_image.mp (sub b.property)
  choose pick present proj using has
  refine ⟨M.attach.image pick,?_,?_,?_⟩
  · intro i hi
    obtain ⟨b,_,rfl⟩ := mem_image.mp hi
    exact present b
  · intro i hi j hj v vi vj
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    obtain ⟨b,_,rfl⟩ := mem_image.mp hj
    simp only [proj] at vi vj
    exact congrArg pick (Subtype.ext (matched a.property b.property vi vj))
  · ext v
    simp only [mem_covered,mem_image,mem_attach,true_and,exists_exists_eq_and]
    constructor
    · rintro ⟨b,vb⟩
      exact ⟨b.val,b.property,proj b ▸ vb⟩
    · rintro ⟨b,hb,vb⟩
      let k : ↥M := ⟨b,hb⟩
      exact ⟨k,(proj k).symm ▸ vb⟩

namespace TopPlacement
abbrev Ticket (n : ℕ) := Site n × Bool × Site n

/-- The support, incidence and all-leftover clauses of the ordinary physical
template, on an explicit list of issued occurrences. -/
structure PhysicalOrdinary {n : ℕ} (q r B : ℕ) (live A : Finset (Site n)) (tickets : Finset (Ticket n)) : Prop where
  disjoint : Disjoint A live
  uniform : ∀ t∈tickets, t.2.2.card=q
  supported : ∀ t∈tickets, t.2.2.powersetCard r⊆ A∪live
  face_load : ∀ f : Site n, f.card=r → (tickets.filter (fun t => f⊆t.2.2)).card≤B
  lower_load : ∀ C : Site n, C.card≤r → (tickets.filter (fun t => C⊆t.2.2)).card ≤ degree (A∪live) C * B
  leftovers : ∀ L⊆live, Robust.OrdinaryDivisible q r n (fun f => if f∈L then 1 else 0) →
    ∃ selected⊆tickets, Matching (fun t : Ticket n => t.2.2.powersetCard r) selected ∧
      covered (fun t : Ticket n => t.2.2.powersetCard r) selected=A∪L

/-- Assign empty copies to unused indices. The original copy data is only
specified on surviving abstract faces and their fixed auxiliary family. -/
def copyOn {V : Type*} [DecidableEq V] (domain : Finset (Finset V)) (J : Finset V → Finset (Finset V)) (f : Finset V) :=
  if f∈domain then J f else ∅

theorem placed_states_on {V : Type*} [DecidableEq V] {q r : ℕ} (Y live : Finset (Finset V)) (used : Finset (Finset V))
    (J extra on off : Finset V→Finset (Finset V))
    (valid : ∀ t∈used, t.powersetCard r⊆live∪Y)
    (distinct : ∀ f∈live∪Y, ∀ g∈live∪Y, f≠g → Disjoint (J f) (J g))
    (apart : ∀ i∈used, ∀ j∈used, i≠j → Disjoint (extra i) (extra j))
    (free : ∀ i∈used, Disjoint (extra i) ((live∪Y).biUnion J))
    (decomposes : ∀ i∈used, IsDecomposition q r (extra i) (off i) ∧
      IsDecomposition q r (extra i ∪ (i.powersetCard r).biUnion J) (on i)) :
    ∃ z : PieceStates used (powersetCard r) (powersetCard r),
      z.copy = copyOn (live∪Y) J ∧ z.additional=extra ∧ z.active=on ∧ z.inactive=off := by
  classical
  let cp := copyOn (live∪Y) J
  have eq (i) (hi : i∈used) : (i.powersetCard r).biUnion cp = (i.powersetCard r).biUnion J :=
    biUnion_congr rfl (fun f hf => ite_eq_left (valid i hi hf))
  refine ⟨⟨cp,extra,on,off,?_,apart,?_,fun i hi => (decomp_matching (decomposes i hi).2).1,
    fun i hi => (decomp_matching (decomposes i hi).1).1,?_,fun i hi => (decomp_matching (decomposes i hi).1).2⟩,
    rfl,rfl,rfl,rfl⟩
  · intro f g ne
    by_cases hf : f∈live∪Y <;> by_cases hg : g∈live∪Y <;> simp [cp,copyOn,hf,hg]
    exact distinct _ hf _ hg ne
  · intro i hi f
    by_cases hf : f∈live∪Y
    · suffices Disjoint (extra i) (J f) by simpa [cp,copyOn,hf] using this
      exact (free i hi).mono_right (fun t ht => mem_biUnion.mpr ⟨f,hf,ht⟩)
    · simp [cp,copyOn,hf]
  · intro i hi
    rw [eq i hi]
    exact (decomp_matching (decomposes i hi).2).2

/-- Assign empty copies to unused indices. The original copy data is only
specified on surviving abstract faces and their fixed auxiliary family. -/
def currentCopy {n : ℕ} (domain : Finset (Site n)) (J : Site n → Finset (Site n)) (f : Site n) :=
  copyOn domain J f

theorem placed_piece_states {n q r : ℕ} (Y live : Finset (Site n)) (used : Finset (Site n))
    (J extra on off : Site n→Finset (Site n))
    (valid : ∀ t∈used, t.powersetCard r⊆live∪Y)
    (distinct : ∀ f∈live∪Y, ∀ g∈live∪Y, f≠g → Disjoint (J f) (J g))
    (apart : ∀ i∈used, ∀ j∈used, i≠j → Disjoint (extra i) (extra j))
    (free : ∀ i∈used, Disjoint (extra i) ((live∪Y).biUnion J))
    (decomposes : ∀ i∈used, IsDecomposition q r (extra i) (off i) ∧
      IsDecomposition q r (extra i ∪ (i.powersetCard r).biUnion J) (on i)) :
    ∃ z : PieceStates used (powersetCard r) (powersetCard r),
      z.copy = currentCopy (live∪Y) J ∧ z.additional=extra ∧ z.active=on ∧ z.inactive=off := placed_states_on Y live used J extra on off valid distinct apart free decomposes

/-- The complete-host information needed for transport on a finite physical ground. -/
structure AbstractPacking {V : Type*} [DecidableEq V] (r B : ℕ) (X Y blocks : Finset (Finset V))
    (accept : Finset (Finset V)→Prop) : Prop where
  rank : ∀f∈X,f.card=r
  disjoint : Disjoint X Y
  supported : ∀Q∈blocks,Q.powersetCard r⊆X∪Y
  face_load : ∀f∈X∪Y,(blocks.filter (f∈powersetCard r ·)).card≤B
  leftovers : ∀L⊆X,accept L → ∃C⊆blocks,Matching (powersetCard r) C ∧ covered (powersetCard r) C=L∪Y

/-- Incidence and exact activation on the actual site/bit/block tickets. -/
structure PhysicalPacking {V : Type*} [DecidableEq V] (q r B : ℕ) (live A : Finset (Finset V)) (tickets : Finset (Finset V × Bool × Finset V)) (accept : Finset (Finset V)→Prop) : Prop where
  disjoint : Disjoint A live
  uniform : ∀ t∈tickets, t.2.2.card=q
  supported : ∀ t∈tickets, t.2.2.powersetCard r⊆ A∪live
  face_load : ∀ f : Finset V, f.card=r → (tickets.filter (fun t => f⊆t.2.2)).card≤B
  lower_load : ∀ C : Finset V, C.card≤r → (tickets.filter (fun t => C⊆t.2.2)).card ≤ degree (A∪live) C * B
  leftovers : ∀ L⊆live, accept L →
    ∃ selected⊆tickets, Matching (fun t : Finset V × Bool × Finset V => t.2.2.powersetCard r) selected ∧
      covered (fun t : Finset V × Bool × Finset V => t.2.2.powersetCard r) selected=A∪L

/-- Transport a static template with an arbitrary leftover predicate through the two states at every surviving site. -/
theorem physical_of_placed {V : Type*} [DecidableEq V] {q r B : ℕ} {accept : Finset (Finset V)→Prop} (empty : accept ∅) (rq : r≤q) {X Y blocks : Finset (Finset V)}
    (abs : AbstractPacking r B X Y blocks accept) (live : Finset (Finset V)) (survive : live⊆X)
    (J extra on off : Finset V→Finset (Finset V)) (fixed : ∀ f∈live, J f={f})
    (distinct : ∀ f∈live∪Y, ∀ g∈live∪Y, f≠g → Disjoint (J f) (J g))
    (apart : ∀ i∈eligible blocks (powersetCard r) X live, ∀ j∈eligible blocks (powersetCard r) X live,
      i≠j → Disjoint (extra i) (extra j))
    (free : ∀ i∈eligible blocks (powersetCard r) X live, Disjoint (extra i) ((live∪Y).biUnion J))
    (dec : ∀ i∈eligible blocks (powersetCard r) X live, IsDecomposition q r (extra i) (off i) ∧
      IsDecomposition q r (extra i ∪ (i.powersetCard r).biUnion J) (on i)) :
    let used := eligible blocks (powersetCard r) X live
    let A := used.biUnion extra ∪ Y.biUnion J
    ∃ tickets, PhysicalPacking q r (2*max 1 B) live A tickets accept ∧
      ∀ i b t, (i,b,t)∈tickets ↔ i∈used ∧ t∈(if b then on i else off i) := by
  classical
  let used := eligible blocks (powersetCard r) X live
  have valid (t) (ht : t∈used) : t.powersetCard r⊆live∪Y := by
    intro f hf
    have data := mem_filter.mp ht
    rcases mem_union.mp (abs.supported t data.1 hf) with x|y
    · exact mem_union_left _ (data.2 (mem_inter.mpr ⟨hf,x⟩))
    · exact mem_union_right _ y
  obtain ⟨z,cp,adds,act,ina⟩ := placed_states_on Y live used J extra on off valid distinct apart free dec
  have cpEq (f) (hf : f∈live∪Y) : z.copy f = J f := by rw [cp,copyOn,ite_eq_left hf]
  have extras : Y.biUnion z.copy = Y.biUnion J := biUnion_congr rfl (fun f hf => cpEq f (mem_union_right _ hf))
  have choice := transport_after_batch blocks (powersetCard r) X live Y
    accept (powersetCard r)
    survive abs.disjoint.symm (fun L hL hdiv => by
      obtain ⟨C,sub,matchC,coverage⟩ := abs.leftovers L hL hdiv
      exact ⟨C,sub,matchC,coverage.trans (union_comm ..)⟩)
    z (fun f hf => (cpEq _ (mem_union_left _ hf)).trans (fixed f hf))
  dsimp only at choice
  rw [extras,adds] at choice
  let A := used.biUnion extra ∪ Y.biUnion J
  let tk := z.occurrences
  have membership (i) (b : Bool) (t) : (i,b,t)∈tk ↔ i∈used ∧ t∈(if b then on i else off i) := by
    rw [show tk=z.occurrences from rfl,z.mem_occurrences,PieceStates.state,act,ina]
  have localSupport (i) (hi : i∈used) : extra i ∪ (i.powersetCard r).biUnion J ⊆ A∪live := by
    intro f hf
    rcases mem_union.mp hf with ex|fromCopy
    · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨i,hi,ex⟩))
    · obtain ⟨s,hs,fs⟩ := mem_biUnion.mp fromCopy
      rcases mem_union.mp (valid _ hi hs) with hl|hy
      · rw [fixed _ hl,mem_singleton] at fs
        exact mem_union_right _ (fs ▸ hl)
      · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨s,hy,fs⟩))
  have shape (u : Finset V × Bool × Finset V) (hu : u∈tk) : u.2.2.card=q ∧ u.2.2.powersetCard r ⊆ A∪live := by
    rcases u with ⟨i,b,t⟩
    obtain ⟨hi,ht⟩ := (membership i b t).mp hu
    cases b
    · exact ⟨(dec _ hi).1.card_eq _ ht,((dec _ hi).1.cliqueEdges_subset ht).trans
        (subset_union_left.trans (localSupport _ hi))⟩
    · exact ⟨(dec _ hi).2.card_eq _ ht,((dec _ hi).2.cliqueEdges_subset ht).trans (localSupport _ hi)⟩
  have absLoad (f : Finset V) : (used.filter (fun i => f∈i.powersetCard r)).card≤B := by
    by_cases h : f∈X∪Y
    · exact (card_le_card (filter_subset_filter _ (filter_subset ..))).trans (abs.face_load _ h)
    · have empty : used.filter (fun i => f∈i.powersetCard r) = ∅ := eq_empty_iff_forall_notMem.mpr
        fun i hi => h (abs.supported _ (mem_filter.mp (mem_filter.mp hi).1).1 (mem_filter.mp hi).2)
      rw [empty,card_empty]
      exact Nat.zero_le _
  have cap (f : Finset V) (fr : f.card=r) : (tk.filter (fun t => f⊆t.2.2)).card≤2*max 1 B := by
    simpa only [mem_powersetCard,fr,true_and,and_true,tk] using z.occurrence_load f absLoad
  refine ⟨tk,⟨choice.1,fun t ht => (shape t ht).1,fun t ht => (shape t ht).2,cap,?_,?_⟩,membership⟩
  · intro C hc
    refine lower_from_face_support tk (fun t => t.2.2) (A∪live) C hc
      (fun t ht => rq.trans_eq (shape t ht).1.symm) (fun t ht => (shape t ht).2) ?_
    intro f hf
    by_cases fr : f.card=r
    · exact cap _ fr
    · exact False.elim (fr (by
        rcases mem_union.mp hf with h|h
        · obtain ⟨M,_,_,cov⟩ := choice.2 ∅ (empty_subset _) empty
          have mem : f∈A∪∅ := mem_union_left _ h
          rw [←cov] at mem
          obtain ⟨t,_,ft⟩ := (mem_covered _).mp mem
          exact (mem_powersetCard.mp ft).2
        · exact abs.rank _ (survive h)))
  · intro L hL div
    obtain ⟨M,sub,matched,cov⟩ := choice.2 L hL div
    have iss : M ⊆ tk.image (fun t => t.2.2) := by
      intro t ht
      obtain ⟨i,hi,here⟩ := mem_biUnion.mp (sub ht)
      rcases mem_union.mp here with hon|hoff
      · exact mem_image.mpr ⟨(i,true,t),(z.mem_occurrences ..).mpr ⟨hi,by simpa [PieceStates.state] using hon⟩,rfl⟩
      · exact mem_image.mpr ⟨(i,false,t),(z.mem_occurrences ..).mpr ⟨hi,by simpa [PieceStates.state] using hoff⟩,rfl⟩
    obtain ⟨S,ss,m,coverage⟩ := lift_block_matching tk (fun t => t.2.2) (powersetCard r) M iss matched
    exact ⟨S,ss,m,coverage.trans cov⟩

/-- Once the additional face sets and their two decompositions are physically
placed, all degree and transport clauses hold on the same labelled list. -/
theorem ordinary_from_placed {q r n B : ℕ} (rq : r≤q) {X Y blocks : Finset (Site n)}
    (abs : AbstractOrdinary q r B X Y blocks) (live : Finset (Site n)) (survive : live⊆X)
    (J extra on off : Site n→Finset (Site n)) (fixed : ∀ f∈live, J f={f})
    (distinct : ∀ f∈live∪Y, ∀ g∈live∪Y, f≠g → Disjoint (J f) (J g))
    (apart : ∀ i∈eligible blocks (powersetCard r) X live, ∀ j∈eligible blocks (powersetCard r) X live,
      i≠j → Disjoint (extra i) (extra j))
    (free : ∀ i∈eligible blocks (powersetCard r) X live, Disjoint (extra i) ((live∪Y).biUnion J))
    (dec : ∀ i∈eligible blocks (powersetCard r) X live, IsDecomposition q r (extra i) (off i) ∧
      IsDecomposition q r (extra i ∪ (i.powersetCard r).biUnion J) (on i)) :
    let used := eligible blocks (powersetCard r) X live
    let A := used.biUnion extra ∪ Y.biUnion J
    ∃ tickets, PhysicalOrdinary q r (2*max 1 B) live A tickets ∧
      ∀ i b t, (i,b,t)∈tickets ↔ i∈used ∧ t∈(if b then on i else off i) := by
  let accept (L : Finset (Site n)) := Robust.OrdinaryDivisible q r n (fun f=>if f∈L then 1 else 0)
  have base : AbstractPacking r B X Y blocks accept :=
    ⟨fun _ hf=>mem_ordinary.mp (abs.reserve_rank hf),abs.disjoint,abs.supported,abs.face_load,abs.leftovers⟩
  obtain ⟨tickets,pack,membership⟩ := physical_of_placed (accept:=accept) (by intro i hi t ht;simp) rq base live survive
    J extra on off fixed distinct apart free dec
  exact ⟨tickets,⟨pack.disjoint,pack.uniform,pack.supported,pack.face_load,pack.lower_load,pack.leftovers⟩,membership⟩

end TopPlacement
end DesignThresholds.Template
