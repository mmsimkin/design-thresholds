module

public import DesignThresholds.SwitchOverload
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

/-! A single overload predicate for all ranks admitted by the ordinary
closing rule. Its coefficient precedes the small request density ν. -/
noncomputable section
namespace DesignThresholds.Switch.RoleHistory
open Finset Shared
open scoped Classical
variable {q r n : ℕ} {A : Type*} [Fintype A] [DecidableEq A] [Zero A]
variable {sw : Pattern q r A} {host : Finset (Finset (Fin n))} {H : Finset (Role sw × Finset (Fin n))}
variable {N : ℕ} {D ν C : ℝ} {p : RoleDraw sw host H N D ν C}

variable {V : Type} [DecidableEq V] {G : Finset (Finset V)} {Y : Finset (Role sw × Finset V)}
    {z : Prepared univ (powersetCard r) G Y N D ν C}
def over_on (s : PhysicalHistory z n) (σ : ℝ) (S : Finset V) : Prop :=
  σ*(n:ℝ)^(r-S.card)<(degree s.used S:ℝ) ∨ σ*(n:ℝ)^(q-S.card)<(degree s.lost S:ℝ)

theorem over_on_mono (a b : PhysicalHistory z n) (used : a.used⊆b.used) (lost : a.lost⊆b.lost) (σ : ℝ)
    (S : Finset V) : over_on a σ S → over_on b σ S :=
  Or.imp (fun small => small.trans_le (Nat.cast_le.mpr (degree_mono used S)))
    (fun small => small.trans_le (Nat.cast_le.mpr (degree_mono lost S)))

def «over» (s : RoleHistory p) (σ : ℝ) (S : Finset (Fin n)) : Prop :=
  σ*(n:ℝ)^(r-S.card)<(degree s.used S:ℝ) ∨ σ*(n:ℝ)^(q-S.card)<(degree s.lost S:ℝ)

theorem over_mono (a b : RoleHistory p) (used : a.used⊆b.used) (lost : a.lost⊆b.lost) (σ : ℝ)
    (S : Finset (Fin n)) : a.over σ S → b.over σ S :=
  Or.imp (fun small => small.trans_le (Nat.cast_le.mpr (degree_mono used S)))
    (fun small => small.trans_le (Nat.cast_le.mpr (degree_mono lost S)))

def price (sw : Pattern q r A) (C B σ : ℝ) :=
  ((((freshFaces q r A).card:ℝ)+1)*2^r+(Fintype.card (Role sw):ℝ)*(C+1)*B*2^q)/σ

theorem price_nonneg (sw : Pattern q r A) {B σ C : ℝ} (cp : 0≤C) (bp : 0≤B) (sp : 0<σ) :
    0≤price sw C B σ := by unfold price; positivity

theorem over_count_on (s : PhysicalHistory z n) {B σ : ℝ} (dp : 0≤D) (cp : 0≤C) (vp : 0≤ν)
    (rank : ∀ t∈G,t.card=q) (slots : (N:ℝ)≤(n:ℝ)^r) (bp : 0≤B) (cap : D≤B*(n:ℝ)^(q-r))
    (sp : 0<σ) (np : 0<n) (rq : r≤q) (j : ℕ) (jr : j≤r) (test : Finset (Finset V)) (sizes : ∀S∈test,S.card=j) :
    ((test.filter (over_on s σ)).card:ℝ)≤price sw C B σ*(ν+s.visits.length/(n:ℝ)^r)*(n:ℝ)^j := by
  have same : test.filter (over_on s σ) =
      Overload.heavy test s.used (σ*(n:ℝ)^(r-j)) ∪ Overload.heavy test s.lost (σ*(n:ℝ)^(q-j)) := by
    ext S
    by_cases rk : S.card=j
    · simp [Overload.heavy,over_on,rk,and_or_left]
    · have out : S∉test := fun hs=>rk (sizes S hs)
      simp [Overload.heavy,out]
  rw [same]
  apply (overloaded_on s dp cp vp rank slots cap sp np rq j jr test sizes).trans
  have j₁ : (r.choose j:ℝ)≤2^r := by exact_mod_cast Nat.choose_le_two_pow r j
  have j₂ : (q.choose j:ℝ)≤2^q := by exact_mod_cast Nat.choose_le_two_pow q j
  unfold price
  gcongr

theorem over_count (s : RoleHistory p) {B σ : ℝ} (dp : 0≤D) (cp : 0≤C) (vp : 0≤ν)
    (rank : ∀ t∈host,t.card=q) (slots : (N:ℝ)≤(n:ℝ)^r) (bp : 0≤B) (cap : D≤B*(n:ℝ)^(q-r))
    (sp : 0<σ) (np : 0<n) (rq : r≤q) (j : ℕ) (jr : j≤r) :
    (((ordinary n j).filter (s.over σ)).card:ℝ)≤price sw C B σ*(ν+s.visits.length/(n:ℝ)^r)*(n:ℝ)^j := by
  exact over_count_on s dp cp vp rank slots bp cap sp np rq j jr (ordinary n j) (fun _ h=>mem_ordinary.mp h)

end DesignThresholds.Switch.RoleHistory
