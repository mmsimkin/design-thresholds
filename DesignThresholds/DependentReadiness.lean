module

public import DesignThresholds.DependentBulkDraw

@[expose] public section

/-! Four physical obstructions control the final packing on a dependent
main sample. Reserve-side counts only inspect the independent action draw. -/
noncomputable section
namespace DesignThresholds.Dependent
open Finset Bulk Bulk.Draw Bulk.Product
open scoped Classical
variable {X E F C : Type*} [Fintype E] [DecidableEq E] [DecidableEq F] [DecidableEq C]
variable {Ω : E→Type*} [∀i,Fintype (Ω i)]

theorem joint_or {w : X→ℝ} {U : Finset X} (nn : ∀x∈U,0≤w x) (L : Law Ω)
    (A B T : X→(∀i,Ω i)→Prop) (cover : ∀x∈U,∀y,T x y → A x y ∨ B x y) :
    jointMass w U L T≤jointMass w U L A+jointMass w U L B := by
  unfold jointMass
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro x hx
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left (prob_le_add L _ _ _ (cover x hx)) (nn x hx)

abbrev Flag (bd : E→Finset F) (U : Finset C) (face : C→F) (Y : Finset F) (i : E) :=
  Outcome (Action (bd i) (Draw.fiber U face) face Y)

def badBall (bd : E→Finset F) (roots : Finset F) (bad : Finset F) (M A : Finset E) (k : ℕ) :=
  ∃e∈roots,k≤(bad.filter (fun f=>NearTwo bd (M∪A) e f)).card

def scarce (bd : E→Finset F) (roots : Finset F) (M A : Finset E) (eligible : E→Prop) (t : ℕ) :=
  ∃f∈roots,(hits bd ((M\A).filter eligible) f).card≤t

def highPair (bd : E→Finset F) (roots : Finset F) (M A : Finset E) (b : ℕ) :=
  ∃p∈pairs roots,b≤((M∪A).filter (fun i=>p.1∈bd i ∧ p.2∈bd i)).card

theorem readiness_mass {w : X→ℝ} {T : Finset X} (nn : ∀x∈T,0≤w x) (M : X→Finset E)
    (bd : E→Finset F) (U : Finset C) (face : C→F) (Y roots : Finset F)
    (inside : ∀i,bd i⊆roots) (ulive : U.image face⊆roots)
    (W : ActionWeights (fun i=>Action (bd i) (Draw.fiber U face) face Y)) (v pick : F→C)
    (vBase : ∀f,face (v f)=f) (pickBase : ∀f,face (pick f)=f) (disj : Disjoint U (Y.image v))
    (eligible : E→Prop) (pos : ∀i,eligible i → ∀f∈bd i,pick f∈U)
    {d b k lam : ℕ} (width : ∀i,(bd i).card=d) (mult : ∀f,(Draw.fiber U face f).card≤lam)
    {u D ξ : ℝ} (hu : 1≤u) (scale : D^(3/4:ℝ)=u^3)
    (ordMean : ∀c∈U,|degreeMean W.law (fun _ o=>ordLabels v o) c-(D-u^3/2)|≤u^3/8)
    (rLower : ∀c∈U,D^(1-ξ)+u^3/8≤degreeMean W.law (fun _ o=>resLabels v o) c)
    (repair : ((k+k*lam*d)*b:ℕ)≤D^(3/4:ℝ)/4) (codeg : (b:ℝ)≤D^(3/4:ℝ)) :
    let A (y : ∀i,Flag bd U face Y i) := ActionWeights.auxSample y
    let rs (c : C) := test (fun i=>resSides (bd i) (Draw.fiber U face) face Y v c)
    jointMass w T W.law (fun x y=>¬RealizedReady bd U face Y W v pick eligible u d b k lam D ξ (mark (M x) y))≤
      jointMass w T W.law (fun x y=>badBall bd roots (badFaces W v u y) (M x) (A y) k)+
      jointMass w T W.law (fun x y=>scarce bd (U.image face) (M x) (A y) eligible ((k+k*lam*d)*b))+
      jointMass w T W.law (fun x y=>highPair bd roots (M x) (A y) b)+
      mass w T*prob W.law (fun y=>∃c∈Y.image v,D≤((Product.sampled (rs c) y).card:ℝ)) := by
  intro A rs
  let L (x : X) (y : ∀i,Flag bd U face Y i) := badBall bd roots (badFaces W v u y) (M x) (A y) k
  let S (x : X) (y : ∀i,Flag bd U face Y i) := scarce bd (U.image face) (M x) (A y) eligible ((k+k*lam*d)*b)
  let P (x : X) (y : ∀i,Flag bd U face Y i) := highPair bd roots (M x) (A y) b
  let V (y : ∀i,Flag bd U face Y i) := ∃c∈Y.image v,D≤((Product.sampled (rs c) y).card:ℝ)
  have cases (x : X) (y : ∀i,Flag bd U face Y i) (fail : ¬RealizedReady bd U face Y W v pick eligible u d b k lam D ξ (mark (M x) y)) :
      ((L x y ∨ S x y) ∨ P x y) ∨ V y := by
    have raw := readiness_cases bd U face Y roots inside ulive W v pick vBase pickBase disj eligible pos width mult
      hu scale ordMean rLower repair codeg (mark (M x) y) fail
    rcases raw with (((ball|short)|pair)|res)
    · exact Or.inl (Or.inl (Or.inl (by simpa only [mark_bad,mark_main,mark_aux] using! ball)))
    · obtain ⟨f,live,small⟩ := short
      exact Or.inl (Or.inl (Or.inr ⟨f,live,by simpa only [sampled_available,repairSample,mark_main,mark_aux] using small⟩))
    · obtain ⟨p,pair,large⟩ := pair
      exact Or.inl (Or.inr ⟨p,pair,by simpa only [sampled_codegree,mark_main,mark_aux] using large⟩)
    · obtain ⟨c,hc,high⟩ := res
      refine Or.inr ⟨c,hc,?_⟩
      change D≤((Product.sampled (rs c) (mark (M x) y)).card:ℝ) at high
      have same : Product.sampled (rs c) (mark (M x) y)=Product.sampled (rs c) y := by
        rw [show Product.sampled (rs c) (mark (M x) y)=_ from sampled_side U face Y v disj c hc (mark (M x) y)]
        rw [show Product.sampled (rs c) y=_ from sampled_side U face Y v disj c hc y]
        rfl
      exact same ▸ high
  have fixed : jointMass w T W.law (fun _ y=>V y)=mass w T*prob W.law V := by
    simp only [jointMass,mass,sum_mul]
  have one := joint_or nn W.law L S (fun x y=>L x y ∨ S x y) (fun _ _ _ h=>h)
  have two := joint_or nn W.law _ P (fun x y=>(L x y ∨ S x y) ∨ P x y) (fun _ _ _ h=>h)
  have three := joint_or nn W.law _ (fun _=>V) _ (fun x _=>cases x)
  exact three.trans (add_le_add (two.trans (add_le_add one le_rfl)) fixed.le)

end DesignThresholds.Dependent
