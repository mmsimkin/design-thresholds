module

public import DesignThresholds.RankOneLedger
public import DesignThresholds.PartiteSwitchHistory
public import DesignThresholds.ArmBudget

@[expose] public section

/-! The finite adaptive rank-one process. A choice is made before querying
a bundle. Its eligibility tests the current reserve, prospective repair
capacity, and the two actual service-history degree bounds. -/
noncomputable section
namespace DesignThresholds.RankOne
open Finset Bulk.Partite Shared Switch ArmLists
open scoped Classical
set_option synthInstance.maxSize 512
variable {q n B M initial : ℕ} {A : Type} [Fintype A] [DecidableEq A] [Zero A]

def coordinates {Q : Face q n} (legal : Q∈partite q n q) : Fin q→Fin n := fun i=>
  have full : Q.image Prod.fst=univ := eq_univ_of_card _ (by simpa using (mem_partite.mp legal).2)
  (mem_image.mp (full ▸ mem_univ i : i∈Q.image Prod.fst)).choose.2

theorem coordinates_eq {Q : Face q n} (legal : Q∈partite q n q) :
    univ.map (Switch.Partite.order (coordinates legal))=Q := by
  have full : Q.image Prod.fst=univ := eq_univ_of_card _ (by simpa using (mem_partite.mp legal).2)
  apply eq_of_subset_of_card_le _ (by simp [(mem_partite.mp legal).1])
  intro v hv
  obtain ⟨i,_,rfl⟩ := mem_map.mp hv
  let w := mem_image.mp (full ▸ mem_univ i : i∈Q.image Prod.fst)
  have same : Switch.Partite.order (coordinates legal) i=w.choose := Prod.ext w.choose_spec.2.symm rfl
  exact same ▸ w.choose_spec.1

structure ArmData (q n : ℕ) (A : Type) [Fintype A] [DecidableEq A] [Zero A] where
  sw : Switch.Pattern q 1 A
  full : Finset (Face q n)
  Z : Finset (Face q n)
  x : Face q n→Mask.Outcome (Mask.Palette q 1)
  H : Finset (Role sw × Face q n)
  N : ℕ
  D : ℝ
  ν : ℝ
  C : ℝ
  draw : Prepared univ (powersetCard 1) (Mask.Partite.host q 1 full Z x) H N D ν C

variable (e : ArmData q n A)
abbrev ArmData.History := PhysicalHistory e.draw n

structure ArmState (e : ArmData q n A) (B M initial : ℕ) (X fixed : Finset (Face q n)) where
  ledger : Ledger q n B M initial X fixed
  history : e.History

namespace ArmState
variable {e} {X fixed : Finset (Face q n)} (s : ArmState e B M initial X fixed)
local notation "St" => ArmState e B M initial X fixed

def room (Q : Face q n) (ok : Bool) :=
  s.ledger.snap.aux.card+X.card+fixed.card+
    (retirements q n M (insert Q s.ledger.tried) (if ok then s.ledger.failed else insert Q s.ledger.failed)).card<n

/-- Being below both global caps is all that rank-one switch overload
requires, since the empty set is the only proper subset of a singleton. -/
def safe (σ : ℝ) :=
  (s.history.used.card:ℝ)≤σ*n ∧ (s.history.lost.card:ℝ)≤σ*(n:ℝ)^q

structure Choice (σ : ℝ) where
  Q : Face q n
  pending : Q∈s.ledger.pending
  regular : Q.powersetCard 1⊆e.full
  capacity : ∀ ok,s.room Q ok
  short : s.safe σ

variable {σ : ℝ}

def choose (σ : ℝ) := if h : Nonempty (s.Choice σ) then some h.some else none

namespace Choice
variable {s} (c : s.Choice σ)

def g := coordinates (s.ledger.snap.snapshot.candidates (mem_sdiff.mp c.pending).1)

theorem order_eq : univ.map (Switch.Partite.order c.g)=c.Q := coordinates_eq _

def options := Switch.available e.sw (Switch.Partite.order c.g) (Mask.Partite.available e.sw c.g e.full e.Z e.x)
  s.history.used (fun i=>Pruning.support (s.history.current i))

def code (f : Fresh q A→Vertex q n) := armCode e.sw (Switch.Partite.order c.g) f

theorem accepted {f} (yes : f∈c.options) : ∃ v : Visit q A n (Vertex q n), ∃ t : e.History,
    v.g=Switch.Partite.order c.g ∧ (∀ i,v.f i∈Switch.Partite.alphabet n i) ∧
    v.faces 1⊆Mask.Partite.vertices e.full e.x ∧
    (∀ a : Arm q 1,(armFace v.g a,v.row e.sw (.inr a))∈c.code f ∧ v.row e.sw (.inr a)∉e.Z) ∧
    t.visits=s.history.visits++[v] ∧ (∀i,t.current i⊆s.history.current i) ∧
    s.history.used⊆t.used ∧ s.history.lost⊆t.lost :=
  Switch.Partite.serve_choice s.history c.g yes Subset.rfl

def nextLedger (b : Bool) : Ledger q n B M initial X fixed :=
  (s.ledger.advance c.Q c.pending b (c.capacity b)).choose

theorem ledger_spec (b : Bool) : (c.nextLedger b).tried=insert c.Q s.ledger.tried ∧
    (c.nextLedger b).failed=(if b then s.ledger.failed else insert c.Q s.ledger.failed) ∧
    (c.nextLedger b).snap.aux.card=s.ledger.snap.aux.card :=
  (s.ledger.advance c.Q c.pending b (c.capacity b)).choose_spec

def next (out : Option (ℕ × (Fresh q A→Vertex q n))) : St :=
  match out with
  | none => ⟨c.nextLedger false,s.history⟩
  | some (_,f) => if yes : f∈c.options then ⟨c.nextLedger true,(c.accepted yes).choose_spec.choose⟩ else s

end Choice

def machine (e : ArmData q n A) (B M initial : ℕ) (X fixed : Finset (Face q n)) (σ : ℝ) :
    Installation (Face q n) (Face q n) (Fresh q A→Vertex q n) (ArmState e B M initial X fixed) where
  faces := partite q n 1
  host := Switch.Partite.armHost q 1 n
  roots st := (st.choose σ).elim ∅ (fun c=>c.Q.powersetCard 1)
  options st := (st.choose σ).elim ∅ Choice.options
  code st f := (st.choose σ).elim ∅ (fun c=>c.code f)
  update st _ out := (st.choose σ).elim st (fun c=>c.next out)

def tolerance (sw : Switch.Pattern q 1 A) {α : ℝ} (ap : 0<α) : ℝ :=
  (Switch.Partite.fresh_trial sw one_pos ap).choose

theorem tolerance_pos (sw : Switch.Pattern q 1 A) {α : ℝ} (ap : 0<α) :
    0<tolerance sw ap := (Switch.Partite.fresh_trial sw one_pos ap).choose_spec.1

theorem supply (e : ArmData q n A) {α : ℝ} (ap : 0<α) :
    let σ := tolerance e.sw ap
    ∀ B M initial X fixed L, 0<n → 2≤(n:ℝ)^(q-1) →
    (∀g : Fin q→Fin n,(univ.map (Switch.Partite.order g)).powersetCard 1⊆e.full →
      α*(n:ℝ)^Fintype.card (Fresh q A)≤(Mask.Partite.available e.sw g e.full e.Z e.x).card) →
    (machine e B M initial X fixed σ).Supply M L (((n:ℝ)^(q-1))⁻¹)
      ((α/2)*Real.exp (-2*(q.choose 1:ℝ))/(1+(q.choose 1:ℝ)*q)^((q.choose 1)*(q-1))) (fun _ _=>True) := by
  intro σ
  have trial := (Switch.Partite.fresh_trial e.sw one_pos ap).choose_spec.2
  intro B M initial X fixed L np large base
  let J := machine e B M initial X fixed σ
  refine ⟨?_,?_,fun _ _ _ _ _ _=>trivial⟩
  · intro st u _ enabled f yes
    cases eq : st.choose σ with
    | none => simp [machine,eq] at yes
    | some c =>
      simp only [machine,eq,Option.elim_some] at yes
      have pool := (mem_filter.mp yes).1
      have raw := (mem_filter.mp (mem_filter.mp pool).1)
      have good := ((mem_uncoloured ..).mp raw.1).1
      have inside := Switch.Partite.code_in_pool e.sw c.g f good raw.2
      simpa only [Installation.localPool,machine,eq,Option.elim_some,Switch.Partite.listPool,c.order_eq] using! inside
  · intro st u _ enabled
    cases eq : st.choose σ with
    | none =>
      have live := enabled.1
      simp [machine,eq] at live
    | some c =>
      have ranks := RoleHistory.ranks_on st.history (fun Q hQ=>(mem_partite.mp (mem_filter.mp hQ).1).1)
      have low := trial n c.g e.full e.Z st.history.used e.x (fun i=>Pruning.support (st.history.current i))
        large np (base c.g (c.order_eq ▸ c.regular)) ranks.1 (by
          intro S _ small
          obtain rfl := card_eq_zero.mp (by omega : S.card=0)
          simpa only [degree,empty_subset,filter_true,card_empty,Nat.sub_zero,pow_one] using! c.short)
      simpa only [Installation.localPool,machine,eq,Option.elim_some,Switch.Partite.listPool,c.order_eq,Choice.options,Choice.code] using low

end ArmState
end DesignThresholds.RankOne
