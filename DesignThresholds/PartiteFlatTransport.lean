module

public import DesignThresholds.PlacedStates
public import DesignThresholds.PartiteAbsorberRefill
public import DesignThresholds.PartitePieceSystem

@[expose] public section

/-! Physical transport through signed copies and two-state absorbers. -/
noncomputable section
namespace DesignThresholds.PartiteLift.Flat
open Finset Shared Template Template.TopPlacement Replacement
open scoped Classical
variable {q h n B w b : ℕ}
abbrev Ticket (q n : ℕ) := Physical q n×Bool×Physical q n

def admissible (q r n : ℕ) (L : Finset (Physical q n)) :=
  Robust.Balanced q r n (fun f=>if f∈L then 1 else 0)

def activeSites (r : ℕ) (blocks X live : Finset (Physical q n)) :=
  eligible blocks (powersetCard r) X live

def aux (sites Y : Finset (Physical q n)) (J : CopiesMap q n) (d : Physical q n→AbsData q n) :=
  sites.biUnion (fun i=>(d i).extra) ∪ Y.biUnion J

def tickets (sites : Finset (Physical q n)) (d : Physical q n→AbsData q n) : Finset (Ticket q n) :=
  sites.biUnion (fun i=>(univ : Finset Bool).biUnion (fun bit=>(if bit then (d i).on else (d i).off).image (fun t=>(i,bit,t))))

@[simp] theorem mem_tickets {sites : Finset (Physical q n)} {d : Physical q n→AbsData q n} {S Q : Physical q n} {bit : Bool} :
    (S,bit,Q)∈tickets sites d ↔ S∈sites ∧ Q∈(if bit then (d S).on else (d S).off) := by cases bit <;> simp [tickets,and_comm,and_left_comm]

theorem transport {X live Y blocks forbidden : Finset (Physical q n)} {G : Set (Physical q n)}
    {P z : RecordMap q n} {F : Grounds q n} {J : CopiesMap q n} {d : Physical q n→AbsData q n}
    {K L : ℕ→ℝ} {ε : ℝ} (rq : h+1≤q)
    (base : AbstractPacking (h+1) B X Y blocks (admissible q (h+1) n)) (sub : live⊆X)
    (copy : CopyStage P G (forbidden∪live) Y h w K ε z J F)
    (absorbers : AbsStage h b G (forbidden∪(live∪Y.biUnion J)) (activeSites (h+1) blocks X live)
      (physicalPiece (h+1) live Y J) L ε d) :
    let sites := activeSites (h+1) blocks X live
    let A := aux sites Y J d
    let T := tickets sites d
    PhysicalPacking q (h+1) (2*max 1 B) live A T (admissible q (h+1) n) ∧
      (∀i∈T,i.2.2∈partite q n q) ∧ A⊆partite q n (h+1) ∧
      (∀f∈A,Robust.GoodFace G f ∧ f∉forbidden) := by
  let sites := activeSites (h+1) blocks X live
  have nil : admissible q (h+1) n ∅ := by intro i hi I hI S hS T hT s t;simp [Robust.projection]
  have apart := base.disjoint.mono_left sub
  have atY (f) (hf : f∈Y) : fragment live Y J f=J f := by simp [fragment,hf,show f∉live from fun inc=>disjoint_left.mp apart inc hf]
  have fixed (f) (hf : f∈live) : fragment live Y J f={f} := ite_eq_left hf
  have distinct (f) (_ : f∈live∪Y) (g) (_ : g∈live∪Y) (ne : f≠g) := fragment_disjoint copy (subset_union_right (s₁:=forbidden)) f g ne
  have copyY : Y.biUnion (fragment live Y J)=Y.biUnion J := biUnion_congr rfl atY
  have joint : (live∪Y).biUnion (fragment live Y J)=live∪Y.biUnion J := by
    rw [union_biUnion,copyY]
    congr 1
    ext f
    simp only [mem_biUnion]
    constructor
    · rintro ⟨g,hg,eq⟩;rw [fixed g hg,mem_singleton] at eq;exact eq ▸ hg
    · intro hf;exact ⟨f,hf,by simp [fixed f hf]⟩
  have safe (S) (hs : S∈sites) : Disjoint (d S).extra ((live∪Y).biUnion (fragment live Y J)) := by
    rw [joint];apply disjoint_left.mpr
    intro f hf bad
    apply ((absorbers.records S hs).safe f hf).2
    exact mem_union_right _ bad
  obtain ⟨T,physical,membership⟩ := physical_of_placed nil rq base live sub (fragment live Y J) (fun S=>(d S).extra)
    (fun S=>(d S).on) (fun S=>(d S).off) fixed distinct absorbers.disjoint safe
    (fun S hs=>⟨(absorbers.records S hs).inactive,by simpa only [union_comm] using! (absorbers.records S hs).active⟩)
  have eq : T=tickets sites d := by ext x; obtain ⟨S,bit,Q⟩ := x;exact (membership ..).trans mem_tickets.symm
  subst T
  rw [copyY] at physical
  refine ⟨physical,?_,?_,?_⟩
  · rintro ⟨S,bit,Q⟩ hQ
    obtain ⟨hs,hQ⟩ := mem_tickets.mp hQ
    apply (absorbers.records S hs).blocks
    cases bit <;> simp_all only [Bool.false_eq_true,ite_false,ite_true,mem_union,true_or,or_true]
  · intro f hf
    rcases mem_union.mp hf with ex|y
    · obtain ⟨S,hs,hf⟩ := mem_biUnion.mp ex;exact (absorbers.records S hs).rank hf
    · obtain ⟨S,hs,hf⟩ := mem_biUnion.mp y;exact (copy.records S hs).rank hf
  · intro f hf
    rcases mem_union.mp hf with ex|y
    · obtain ⟨S,hs,hf⟩ := mem_biUnion.mp ex
      obtain ⟨good,no⟩ := (absorbers.records S hs).safe f hf
      exact ⟨good,fun inc=>no (mem_union_left _ inc)⟩
    · obtain ⟨S,hs,hf⟩ := mem_biUnion.mp y
      obtain ⟨good,no⟩ := (copy.records S hs).safe f hf
      exact ⟨good,fun inc=>no (mem_union_left _ inc)⟩

end DesignThresholds.PartiteLift.Flat
