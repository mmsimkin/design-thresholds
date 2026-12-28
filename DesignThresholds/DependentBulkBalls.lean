module

public import DesignThresholds.DependentBulkLaw
public import DesignThresholds.BulkBadFaces

@[expose] public section

set_option backward.isDefEq.respectTransparency false

/-! Radius-two exceptional neighbourhoods after fixing the full main draw.
The remaining categorical auxiliary outcomes are independent on this fibre. -/
noncomputable section
namespace DesignThresholds.Dependent
open Finset Bulk Bulk.Product
open scoped Classical
variable {X E F C : Type*} [Fintype E] [DecidableEq E] [DecidableEq F]
variable {Ω : E→Type*} [∀i,Fintype (Ω i)]

def withFixed (H : Finset E) (aux : ∀i,Finset (Ω i)) (i : E) : Finset (Ω i) :=
  if i∈H then univ else aux i

theorem sampled_fixed (H : Finset E) (aux : ∀i,Finset (Ω i)) (y : ∀i,Ω i) :
    sampled (withFixed H aux) y=H∪sampled aux y := by
  ext i
  by_cases mem : i∈H <;> simp [sampled,withFixed,mem]

theorem fixed_star_mean (L : Law Ω) (bd : E→Finset F) (f : F) (H : Finset E)
    (aux : ∀i,Finset (Ω i)) :
    (∑i∈star bd f,∑o∈withFixed H aux i,L.p i o)≤((H∩star bd f).card:ℝ)+∑i∈star bd f,∑o∈aux i,L.p i o := by
  calc _ ≤ ∑i∈star bd f,((if i∈H then (1:ℝ) else 0)+∑o∈aux i,L.p i o) := by
              apply sum_le_sum
              intro i _
              by_cases m : i∈H
              · simp [withFixed,m,L.total,sum_nonneg fun o _=>L.nonneg i o]
              · simp [withFixed,m]
       _ = _ := by simp only [sum_add_distrib,sum_boole,filter_mem_eq_inter,inter_comm H]

theorem fixed_exceptional_balls [DecidableEq C] (L : Law Ω) (H : Finset E)
    (bd : E→Finset F) (aux : ∀i,Finset (Ω i))
    {d k lam : ℕ} (hd : 0<d) (width : ∀i,(bd i).card≤d) {B A : ℝ} (bp : 0≤B) (ap : 0≤A)
    (main : ∀f,((H∩star bd f).card:ℝ)≤B)
    (auxMean : ∀f,∑i∈star bd f,∑o∈aux i,L.p i o≤A)
    (copies : F→Finset C) (face : C→F) (projects : ∀f c,c∈copies f → face c=f)
    (cap : ∀f,(copies f).card≤lam) (edge : Fin 3→∀i,Ω i→Finset C)
    (edgeWidth : ∀a i o,(edge a i o).card≤d) (sgn : Fin 3→ℝ) (sign : ∀a,sgn a=1 ∨ sgn a = -1)
    {u : ℝ} (hu : 1≤u) (big : 96*d≤u^3)
    (means : ∀f c,c∈copies f → ∀a,degreeMean L (edge a) c≤2*u^4)
    (bad : (∀i,Ω i)→F→Prop) (witness : ∀y f,bad y f → Exceptional L copies edge sgn u y f)
    (roots faces : Finset F) :
    prob L (fun y=>∃e∈roots,k≤(faces.filter (fun f=>NearTwo bd (H∪sampled aux y) e f ∧ bad y f)).card)≤
      roots.card*((1+d*((2*k:ℕ)+(B+A)))^(2*k)*(((3*lam:ℕ):ℝ)^k*Real.exp (-(k:ℝ)*u^2/(65536*d)))) := by
  simpa only [sampled_fixed] using exceptional_balls L bd (withFixed H aux) hd width (add_nonneg bp ap)
    (fun f=>(fixed_star_mean L bd f H aux).trans (add_le_add (main f) (auxMean f))) copies face projects cap
    edge edgeWidth sgn sign hu big means bad witness roots faces (k:=k)

end DesignThresholds.Dependent
