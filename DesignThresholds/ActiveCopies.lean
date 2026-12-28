module

public import DesignThresholds.ChoicePieces
public import DesignThresholds.RoutePartition

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Count the active block and pair pieces separately at each physical copy.
At an auxiliary copy the pairing supplies both states for every choice. -/
noncomputable section
namespace DesignThresholds.PartiteList.Choices
open Finset PartiteBox
open scoped Classical
variable {F T : Type} [Fintype F] [Fintype T] {rows : T→Finset F} {X : Finset F} (G : Network rows X)

def inPair (f : F) (u : At G f) (e : PairAt G f) := Sum.elim (fun n => e.val.1=n) (fun p => e.val.2=p) u

def atIndex (f : F) : PairAt G f ↪ ((v : F) × PairAt G v) := ⟨Sigma.mk f,fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩

theorem local_member (f : F) (u : At G f) (e : PairAt G f) :
    (⟨f,u⟩ : Atom G)∈members G (.inr ⟨f,e⟩) ↔ inPair G f u e := by
  cases u with
  | inl a => simp [members,inPair,negAtom,posAtom,eq_comm]
  | inr a => simp [members,inPair,negAtom,posAtom,eq_comm]

theorem routed_count (U : ∀ f,Finset (PairAt G f)) (f : F) (u : At G f) :
    ((univ.sigma U).filter (fun j => (⟨f,u⟩ : Atom G)∈members G (.inr j))).card=
      ((U f).filter (inPair G f u)).card := by
  let rhs := (U f).filter (inPair G f u)
  have eq : ((univ.sigma U).filter (fun j => (⟨f,u⟩ : Atom G)∈members G (.inr j)))=rhs.map (atIndex G f) := by
    ext j;rcases j with ⟨g,e⟩
    constructor
    · intro h
      obtain ⟨chosen,inc⟩ := mem_filter.mp h
      have same : f=g := by
        rcases mem_insert.mp inc with eq|eq
        · exact congrArg Sigma.fst eq
        · exact congrArg Sigma.fst (mem_singleton.mp eq)
      subst g
      exact mem_map.mpr ⟨e,mem_filter.mpr ⟨(mem_sigma.mp chosen).2,(local_member G ..).mp inc⟩,rfl⟩
    · intro h
      obtain ⟨e',he',eq⟩ := mem_map.mp h
      cases eq
      exact mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_univ _,(mem_filter.mp he').1⟩,(local_member G ..).mpr (mem_filter.mp he').2⟩
  rw [eq,card_map]

def keptChoice (P M : Finset T) (c : T×Bool) := if c.2 then c.1∉P else c.1∉M

def enabledAt (P M : Finset T) (Y : Finset F) (a : Atom G) :=
  Sum.elim (enabled (leftSet rows P a.1)) (enabled (rightSet rows X M Y a.1)) a.2

theorem activate_at (P M : Finset T) (Y : Finset F) (U : ∀ f,Finset (PairAt G f))
    (neg : ∀ f a,((U f).filter (fun e => e.val.1=a)).card=if enabled (leftSet rows P f) a then 1 else 0)
    (pos : ∀ f b,((U f).filter (fun e => e.val.2=b)).card=if enabled (rightSet rows X M Y f) b then 1 else 0)
    (a : Atom G) :
    let used := (univ.filter (keptChoice P M)).disjSum (univ.sigma U)
    (used.filter (fun j => a∈members G j)).card=if actual G a=true ∧ a.1∉Y then 0 else 1 := by
  intro used
  let C := univ.filter (keptChoice P M)
  let H := univ.sigma U
  have eq : used.filter (fun j => a∈members G j)=
      (C.filter (fun c => owner G a=some c)).disjSum (H.filter (fun j => a∈members G (.inr j))) := by
    ext j;cases j <;> simp [used,C,H,members]
  have choice : (C.filter (fun c => owner G a=some c)).card=if ∃ c,owner G a=some c ∧ keptChoice P M c then 1 else 0 := by
    cases w : owner G a with
    | none => simp
    | some c =>
      have pick : C.filter (fun x => some c=some x)=if keptChoice P M c then {c} else ∅ := by
        ext x;by_cases h : keptChoice P M c <;> by_cases eq : x=c <;> simp [C,h,eq,Ne.symm]
      rw [pick]
      by_cases h : keptChoice P M c <;> simp [h]
  have bound : (H.filter (fun j => a∈members G (.inr j))).card=if enabledAt G P M Y a then 1 else 0 := by
    rcases a with ⟨f,n|p⟩
    · apply (routed_count G U f (.inl n)).trans
      convert neg f n using 1
      · congr 1;ext e;simp [inPair]
      · rfl
    · apply (routed_count G U f (.inr p)).trans
      convert pos f p using 1
      · congr 1;ext e;simp [inPair]
      · rfl
  rw [eq,card_disjSum,choice,bound]
  rcases a with ⟨f,(n|p)⟩
  · rcases n with (u|v)
    · by_cases h : u.val∈P <;> simp [owner,actual,enabledAt,enabled,leftSet,keptChoice,h]
    · simp [owner,actual,enabledAt,enabled]
  · rcases p with (u|v)
    · rcases u with (u|i)
      · by_cases h : u.val∈M <;> simp [owner,actual,enabledAt,enabled,rightSet,leftSet,keptChoice,h]
      · by_cases h : f∈Y <;> simp [owner,actual,enabledAt,enabled,rightSet,h]
    · simp [owner,actual,enabledAt,enabled]

end DesignThresholds.PartiteList.Choices
