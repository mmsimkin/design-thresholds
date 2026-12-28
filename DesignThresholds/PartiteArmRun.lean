module

public import DesignThresholds.PartiteSwitchHistory
public import DesignThresholds.ClosedArmTail
public import DesignThresholds.ArmBudget
public import DesignThresholds.MachineSafety

@[expose] public section

/-! Actual fresh-list trials at every partite rank. The selected root fixes
the physical switch, its current history and its arm-incidence pool. -/
noncomputable section
namespace DesignThresholds.Switch.Partite.Run
open Finset Bulk.Partite Shared ArmLists Filter
open scoped Classical
set_option synthInstance.maxSize 512
variable {q r n M N : ℕ} {A : Type} [Fintype A] [DecidableEq A] [Zero A]

abbrev Face (q n : ℕ) := Finset (Vertex q n)

structure Data (q r n : ℕ) (A : Type) [Fintype A] [DecidableEq A] [Zero A] where
  sw : Pattern q r A
  full : Finset (Face q n)
  Z : Finset (Face q n)
  x : Face q n→Mask.Outcome (Mask.Palette q r)
  H : Finset (Role sw × Face q n)
  N : ℕ
  D : ℝ
  ν : ℝ
  C : ℝ
  draw : Prepared univ (powersetCard r) (Mask.Partite.host q r full Z x) H N D ν C

abbrev Data.History (e : Data q r n A) := PhysicalHistory e.draw n
variable {e : Data q r n A} {σ : ℝ}

structure Root (e : Data q r n A) (hist : e.History) (σ : ℝ) where
  g : Fin q→Fin n
  allowed : (univ.map (order g)).powersetCard r⊆e.full
  safe : ∀S⊆univ.map (order g),S.card<r → (degree hist.used S:ℝ)≤σ*(n:ℝ)^(r-S.card) ∧
    (degree hist.lost S:ℝ)≤σ*(n:ℝ)^(q-S.card)

namespace Root
variable {s : e.History} (c : Root e s σ)
def options := Switch.available e.sw (order c.g) (Mask.Partite.available e.sw c.g e.full e.Z e.x)
  s.used (fun i=>Pruning.support (s.current i))
def code (f : Fresh q A→Vertex q n) := armCode e.sw (order c.g) f
theorem served {f} (yes : f∈c.options) : Served s c.g (c.code f) := serve_choice s c.g yes Subset.rfl
end Root

structure Policy (S : Type*) (e : Data q r n A) (σ : ℝ) where
  history : S→e.History
  Choice : S→Type
  pick : (s:S)→Option (Choice s)
  root : (s:S)→Choice s→Root e (history s) σ
  step : (s:S)→(c : Choice s)→ Option (↥(root s c).options)→S

namespace Policy
variable {S : Type*} (P : Policy S e σ)
def next (s : S) (c : P.Choice s) : Option (ℕ×(Fresh q A→Vertex q n)) → S
  | none => P.step s c none
  | some (_,f) => if yes : f∈(P.root s c).options then P.step s c (some ⟨f,yes⟩) else s

def machine : Installation (Face q n) (Face q n) (Fresh q A→Vertex q n) S where
  faces := partite q n r
  host := armHost q r n
  roots s := (P.pick s).elim ∅ (fun c=>(univ.map (order (P.root s c).g)).powersetCard r)
  options s := (P.pick s).elim ∅ (fun c=>(P.root s c).options)
  code s f := (P.pick s).elim ∅ (fun c=>(P.root s c).code f)
  update s _ out := (P.pick s).elim s (fun c=>P.next s c out)
end Policy

def tolerance (sw : Pattern q r A) (hr : 0<r) {α : ℝ} (ap : 0<α) : ℝ := (fresh_trial sw hr ap).choose
theorem tolerance_pos (sw : Pattern q r A) (hr : 0<r) {α : ℝ} (ap : 0<α) : 0<tolerance sw hr ap := (fresh_trial sw hr ap).choose_spec.1

theorem Policy.supply {S : Type*} (hr : 0<r) {α : ℝ} (ap : 0<α) (P : Policy S e (tolerance e.sw hr ap))
    (M L : ℕ) (np : 0<n) (large : 2≤(n:ℝ)^(q-r))
    (base : ∀g : Fin q→Fin n,(univ.map (order g)).powersetCard r⊆e.full →
      α*(n:ℝ)^Fintype.card (Fresh q A)≤(Mask.Partite.available e.sw g e.full e.Z e.x).card) :
    P.machine.Supply M L (((n:ℝ)^(q-r))⁻¹) (Machine.ClosingSetup.armRate q r α) (fun _ _=>True) := by
  have trial := (fresh_trial e.sw hr ap).choose_spec.2
  refine ⟨?_,?_,fun _ _ _ _ _ _=>trivial⟩
  · intro st u _ enabled f yes
    cases eq : P.pick st with
    | none => simp [Policy.machine,eq] at yes
    | some c =>
      simp only [Policy.machine,eq,Option.elim_some] at yes
      have pool := (mem_filter.mp yes).1
      have raw := (mem_filter.mp (mem_filter.mp pool).1)
      have good := ((mem_uncoloured ..).mp raw.1).1
      have sub := code_in_pool e.sw (P.root st c).g f good raw.2
      simpa only [Installation.localPool,Policy.machine,eq,Option.elim_some,listPool,Root.code] using sub
  · intro st u _ enabled
    cases eq : P.pick st with
    | none =>
      have no := enabled.1
      simp [Policy.machine,eq] at no
    | some c =>
      have ranks := RoleHistory.ranks_on (P.history st) (fun Q hQ=>(mem_partite.mp (mem_filter.mp hQ).1).1)
      have low := trial n (P.root st c).g e.full e.Z (P.history st).used e.x (fun i=>Pruning.support ((P.history st).current i))
        large np (base _ (P.root st c).allowed) ranks.1 (P.root st c).safe
      simpa only [Installation.localPool,Policy.machine,eq,Option.elim_some,listPool,Root.options,Root.code] using! low

/-- The stopped failure-count estimate holds simultaneously at every prefix
of any typed scheduling and repair policy on the fixed physical arm source. -/
theorem failure_rate (q h M : ℕ) (rq : h+1≤q) (mp : 0<M) {α φ : ℝ} (ap : 0<α) (fp : 0<φ) (a : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ (e : Data q (h+1) n A) {S : Type*} (P : Policy S e (tolerance e.sw (Nat.succ_pos h) ap)) (s : S),
    2≤(n:ℝ)^(q-(h+1)) →
    (∀g : Fin q→Fin n,(univ.map (order g)).powersetCard (h+1)⊆e.full →
      α*(n:ℝ)^Fintype.card (Fresh q A)≤(Mask.Partite.available e.sw g e.full e.Z e.x).card) →
    let p := ((n:ℝ)^(q-(h+1)))⁻¹
    let L := listCount n
    let k := M*(partite q n (h+1)).card
    Bernoulli.prob (P.machine.unread M L (fun _=>0)) p (fun F=>∃j≤k,
      φ*(n:ℝ)^(h+1)<((P.machine.exposure M L).count j (s,fun _=>0) F:ℝ))≤(n:ℝ)^(-a) := by
  let c := Machine.ClosingSetup.armRate q (h+1) α
  let C := M*q.choose (h+1)
  have cp : 0<c := Machine.ClosingSetup.armRate_pos ap
  have Cpos : 0<C := Nat.mul_pos mp (Nat.choose_pos rq)
  filter_upwards [failure_budget_small cp C (Nat.succ_pos h) fp,
    Machine.ClosingSetup.prefix_rates h C Cpos cp fp (show (0:ℝ)<1 by norm_num) a,eventually_ge_atTop (1:ℕ)] with n budget decay np
  intro e S P s sized base p L k
  have pp : 0≤p := by dsimp [p];positivity
  have hi : p≤1 := inv_le_one_of_one_le₀ (by linarith only [sized])
  have cap : (k:ℝ)≤(C:ℝ)*(n:ℝ)^(h+1) := by
    simp only [k,C,card_partite,Nat.cast_mul,Nat.cast_pow,mul_assoc,le_refl]
  have prob := P.machine.prefix_bound np (show (1:ℝ)≤C by exact_mod_cast Cpos) pp hi cp.le
    (P.supply (Nat.succ_pos h) ap M L np sized base) (s:=s) trivial cap
  refine (Bernoulli.prob_mono_event pp hi ?_).trans (prob.trans (by simpa only [one_mul] using decay.2))
  rintro F _ ⟨j,hj,high⟩
  exact ⟨j,hj,(budget k cap).trans high.le⟩

end DesignThresholds.Switch.Partite.Run
